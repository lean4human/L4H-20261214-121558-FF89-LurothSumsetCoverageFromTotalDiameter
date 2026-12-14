import Target

open Filter Topology

noncomputable def LD (d : ℕ) : ℝ := ((d : ℝ)-1) / (d * ((d : ℝ)-1)-1)
noncomputable def LA (d : ℕ) : ℝ := (d : ℝ) * (d-1)
noncomputable def LF (d : ℕ) (x : ℝ) := 1 / (d : ℝ) + x / LA d

theorem laBound {d : ℕ} (hd : 2 ≤ d) : 2 ≤ LA d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold LA
  nlinarith

theorem ldFacts {d : ℕ} (hd : 2 ≤ d) :
    0 < LD d ∧ LD d ≤ 1 ∧ LD d ≤ 2 / (d : ℝ) ∧ LF d (LD d) = LD d := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have b := laBound hd
  unfold LA at b
  have ha : 0 < (d : ℝ) * (d-1)-1 := by linarith
  have hp : 0 < (d : ℝ) := by linarith
  unfold LD LF LA
  refine ⟨div_pos (by linarith) ha, (div_le_one ha).2 ?_, (div_le_div_iff₀ ha hp).2 ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hm : 0 < (d : ℝ) - 1 := by linarith
    field_simp
    ring

theorem lfAnti {d e : ℕ} (hd : 2 ≤ d) (he : d ≤ e) {x : ℝ} (hx : 0 ≤ x) :
    LF e x ≤ LF d x := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have l : (d : ℝ) ≤ e := by exact_mod_cast he
  have b := laBound hd
  unfold LF
  apply add_le_add (one_div_le_one_div_of_le (by linarith) l)
  apply div_le_div_of_nonneg_left hx (by linarith)
  unfold LA
  exact mul_le_mul l (by linarith) (by linarith) (by linarith)

theorem lfMono {d : ℕ} (hd : 2 ≤ d) : Monotone (LF d) := by
  intro x y h
  have b := laBound hd
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by linarith : 0 ≤ LA d))

/-- Finite prefixes followed by the repeated maximal digit. -/
inductive LWord (k N : ℕ) : ℝ → Prop
  | base : LWord k N (LD N)
  | step {d : ℕ} {x : ℝ} : k ≤ d → d ≤ N → LWord k N x → LWord k N (LF d x)

def LK (k N : ℕ) : Set ℝ := closure {x | LWord k N x}

theorem lkBound {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) :
    LK k N ⊆ Set.Icc (LD N) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  change LWord k N x at hx
  induction hx with
  | base => exact ⟨le_rfl,(ldFacts (hk.trans hN)).2.1⟩
  | @step d x hd he _ ih =>
    have h := hk.trans hd
    have a := ldFacts (hk.trans hN)
    have u : LF 2 1 = 1 := by norm_num [LF, LA]
    exact ⟨a.2.2.2.ge.trans ((lfAnti h he a.1.le).trans (lfMono h ih.1)),
      (lfMono h ih.2).trans ((lfAnti le_rfl h zero_le_one).trans u.le)⟩

theorem lkCompact {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) : IsCompact (LK k N) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (lkBound hk hN)

theorem lkTail {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) (x : LK k N) :
    ∃ d : ℕ, ∃ y : LK k N, k ≤ d ∧ d ≤ N ∧ x.val = LF d y.val := by
  let U := ⋃ d ∈ Set.Icc k N, LF d '' LK k N
  have hU : IsClosed U := by
    apply (Set.finite_Icc k N).isClosed_biUnion
    intro d _
    exact ((lkCompact hk hN).image (show Continuous (LF d) by unfold LF; fun_prop)).isClosed
  have sub : LK k N ⊆ U := by
    apply closure_minimal _ hU
    intro z hz
    change LWord k N z at hz
    cases hz with
    | base =>
      exact Set.mem_iUnion₂.mpr ⟨N, ⟨hN,le_rfl⟩, LD N,
        subset_closure (LWord.base (k := k) (N := N)), (ldFacts (hk.trans hN)).2.2.2⟩
    | @step d y hd he hy => exact Set.mem_iUnion₂.mpr ⟨d, ⟨hd,he⟩, y, subset_closure hy, rfl⟩
  obtain ⟨d,hd,y,hy,eq⟩ := Set.mem_iUnion₂.mp (sub x.property)
  exact ⟨d,⟨y,hy⟩, hd.1, hd.2, eq.symm⟩

theorem lkSeries {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) (x : LK k N) :
    x.val ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ digits : ℕ → ℕ, (∀ i, k ≤ digits i) ∧
    HasSum (fun i => 1 / ((digits i : ℝ) * (Finset.range i).prod
      (fun j => (digits j : ℝ) * ((digits j : ℝ) - 1)))) x.val := by
  have hb := lkBound hk hN x.property
  have hp := (ldFacts (hk.trans hN)).1
  choose digit tail ht using lkTail hk hN
  let u : ℕ → LK k N := fun i => (tail^[i]) x
  let d : ℕ → ℕ := fun i => digit (u i)
  let p : ℕ → ℝ := fun i => ∏ j ∈ Finset.range i, LA (d j)
  have hd (i : ℕ) : 2 ≤ d i := hk.trans (ht (u i)).1
  have eq (i : ℕ) : (u i).val = LF (d i) (u (i+1)).val := by
    simpa only [d, u, Function.iterate_succ_apply'] using (ht (u i)).2.2
  have pl (i : ℕ) : (2:ℝ)^i ≤ p i := by
    induction i with
    | zero => simp [p]
    | succ i ih =>
      have h : p (i+1) = p i * LA (d i) := Finset.prod_range_succ _ _
      rw [pow_succ, h]
      exact mul_le_mul ih (laBound (hd i)) (by norm_num) (le_trans (by positivity) ih)
  have pp (i : ℕ) : 0 < p i := lt_of_lt_of_le (by positivity) (pl i)
  refine ⟨⟨hp.trans_le hb.1, hb.2⟩, d, fun i => (ht (u i)).1, ?_⟩
  change HasSum (fun i => 1 / ((d i : ℝ) * p i)) x.val
  have he (i : ℕ) : (∑ j ∈ Finset.range i, 1 / ((d j : ℝ) * p j)) =
      x.val - (u i).val / p i := by
    induction i with
    | zero => simp [p, u]
    | succ i ih =>
      have h : p (i+1) = p i * LA (d i) := Finset.prod_range_succ _ _
      rw [Finset.sum_range_succ, ih, eq i, h]
      unfold LF
      ring
  have tz : Tendsto (fun i => (u i).val / p i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun i : ℕ => 1 / (2:ℝ)^i) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    · intro i
      exact div_nonneg (hp.le.trans (lkBound hk hN (u i).property).1) (pp i).le
    · intro i
      exact (div_le_div_of_nonneg_right (lkBound hk hN (u i).property).2 (pp i).le).trans
        (one_div_le_one_div_of_le (by positivity) (pl i))
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => div_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg _) (pp i).le)) _).2
  simp_rw [he]
  simpa using (tendsto_const_nhds (x := x.val)).sub tz

/-- A prefix acts by x ↦ b + s*x. The next digit is at least d. -/
structure LBox where
  b : ℝ
  s : ℝ
  d : ℕ

noncomputable def LBox.lo (B : LBox) (N : ℕ) := B.b + B.s * LD N
noncomputable def LBox.hi (B : LBox) (k : ℕ) := B.b + B.s * LF B.d (LD k)
noncomputable def LBox.pr (B : LBox) := B.s / ((B.d : ℝ) * (B.d+1))
noncomputable def LBox.cost (B : LBox) (N : ℕ) := B.s * (2 * (N:ℝ) - B.d)
noncomputable def LBox.left (B : LBox) : LBox := ⟨B.b, B.s, B.d+1⟩
noncomputable def LBox.right (B : LBox) (k : ℕ) : LBox :=
  ⟨B.b + B.s * (1 / (B.d:ℝ)), B.s / LA B.d, k⟩

structure LBox.OK (B : LBox) (k N : ℕ) : Prop where
  low : k ≤ B.d
  high : B.d ≤ N
  pos : 0 < B.s
  reach : ∀ x, LWord k N x → LWord k N (B.b + B.s * x)

theorem ldLe {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) : LD N ≤ LD k := by
  have a := ldFacts (hk.trans hN)
  have b := ldFacts hk
  have c := lfAnti hk hN a.1.le
  rw [a.2.2.2] at c
  have h := laBound hk
  have v : 0 < LA k := by linarith
  have l := b.2.2.2
  unfold LF at c l
  have e : LD N - LD k ≤ (LD N - LD k) / LA k := by
    rw [sub_div]
    linarith
  by_contra! hbad
  nlinarith [(le_div_iff₀ v).mp e]

theorem LBox.bounds {B : LBox} {k N : ℕ} (o : B.OK k N) (hk : 2 ≤ k) :
    0 < B.pr ∧ B.pr ≤ B.s ∧ B.s ≤ B.pr * ((N:ℝ)*(N+1)) ∧
    B.s ≤ B.cost N ∧ B.hi k - B.lo N ≤ B.s := by
  have h := hk.trans o.low
  have d : (2:ℝ) ≤ B.d := by exact_mod_cast h
  have e : (B.d:ℝ) ≤ N := by exact_mod_cast o.high
  have v := o.pos
  have q : 1 ≤ (B.d:ℝ) * (B.d+1) := by nlinarith
  have z : 0 < (B.d:ℝ) * (B.d+1) := by linarith
  have hp : 0 < B.pr := div_pos v z
  refine ⟨hp, div_le_self v.le q, ?_, ?_, ?_⟩
  · have eq : B.pr * ((B.d:ℝ)*(B.d+1)) = B.s := div_mul_cancel₀ _ z.ne'
    exact eq.ge.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul e (by linarith) (by linarith) (by linarith)) hp.le)
  · unfold LBox.cost
    nlinarith
  · have t := ldFacts hk
    have l := (lfAnti hk o.low t.1.le).trans (t.2.2.2.le.trans t.2.1)
    have p := (ldFacts (h.trans o.high)).1
    unfold LBox.hi LBox.lo
    nlinarith

theorem LBox.split {B : LBox} {k N : ℕ} (o : B.OK k N) (hk : 2 ≤ k) :
    (B.right k).OK k N ∧ (B.right k).hi k = B.hi k ∧
    (B.right k).pr ≤ B.pr ∧ (B.right k).cost N + B.pr ≤ B.cost N ∧
    B.pr * (LD k - LD N) ≤ (B.right k).hi k - (B.right k).lo N ∧
    (B.d = N → (B.right k).lo N = B.lo N) := by
  have h := hk.trans o.low
  have hd : (2 : ℝ) ≤ B.d := by exact_mod_cast h
  have hn : (B.d : ℝ) ≤ N := by exact_mod_cast o.high
  have kk : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have b := laBound h
  have v := o.pos
  have q : 0 < LA B.d := by linarith
  have p := LBox.bounds o hk
  have c := ldLe hk (o.low.trans o.high)
  have ex (x : ℝ) : (B.right k).b + (B.right k).s * x = B.b + B.s * LF B.d x := by
    unfold LBox.right LF
    dsimp
    ring
  have su : B.s / LA B.d ≤ B.s / 2 :=
    div_le_div_of_nonneg_left v.le (by norm_num) b
  have eq : (B.right k).hi k = B.hi k := by
    unfold LBox.hi
    rw [ex]
    change B.b + B.s * LF B.d (LF k (LD k)) = _
    rw [(ldFacts hk).2.2.2]
  refine ⟨⟨le_rfl,o.low.trans o.high,div_pos v q,?_⟩,eq,?_,?_,?_,?_⟩
  · intro x hx
    rw [ex]
    exact o.reach _ (.step o.low o.high hx)
  · change B.s / LA B.d / ((k:ℝ)*(k+1)) ≤ B.s / ((B.d:ℝ)*(B.d+1))
    have eqv : B.s / LA B.d / ((k:ℝ)*(k+1)) = B.s / (LA B.d * ((k:ℝ)*(k+1))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [eqv]
    apply div_le_div_of_nonneg_left v.le (by positivity)
    have hk6 : 6 ≤ (k:ℝ)*(k+1) := by nlinarith
    have f := mul_le_mul_of_nonneg_left hk6 q.le
    unfold LA at f ⊢
    nlinarith
  · change B.s / LA B.d * (2*(N:ℝ) - k) + B.pr ≤ B.s * (2*(N:ℝ)-B.d)
    have hkn : (k:ℝ) ≤ N := by exact_mod_cast o.low.trans o.high
    nlinarith [mul_le_mul_of_nonneg_right su (show 0 ≤ 2*(N:ℝ) - k by linarith),
      p.2.1, mul_le_mul_of_nonneg_left hn v.le, mul_le_mul_of_nonneg_left kk v.le]
  · have t : B.pr ≤ B.s / LA B.d :=
      div_le_div_of_nonneg_left v.le q (by unfold LA; nlinarith)
    rw [eq]
    unfold LBox.lo LBox.hi
    rw [ex]
    convert mul_le_mul_of_nonneg_right t (sub_nonneg.mpr c) using 1
    unfold LF
    ring
  · intro e
    unfold LBox.lo
    rw [ex, e, (ldFacts (h.trans o.high)).2.2.2]

theorem LBox.more {B : LBox} {k N : ℕ} (o : B.OK k N) (hk : 2 ≤ k) (hn : B.d < N) :
    B.left.OK k N ∧ B.left.pr ≤ B.pr ∧ B.left.cost N + B.pr ≤ B.cost N ∧
    B.pr * (LD k - LD N) ≤ B.left.hi k - B.left.lo N ∧
    (B.right k).lo N - B.left.hi k ≤ B.pr * (1 - LD k + 3*LD N) := by
  have h := hk.trans o.low
  have hd : (2 : ℝ) ≤ B.d := by exact_mod_cast h
  have v := o.pos
  have a := (ldFacts (h.trans o.high)).1
  have l := (lfAnti (Nat.le_succ_of_le h) hn a.le)
  rw [(ldFacts (h.trans o.high)).2.2.2] at l
  have e : LA (B.d+1) = (B.d:ℝ) * (B.d+1) := by unfold LA; push_cast; ring
  have p := (LBox.bounds o hk).2.1
  refine ⟨⟨Nat.le_succ_of_le o.low,hn,v,o.reach⟩,?_,?_,?_,?_⟩
  · unfold LBox.pr LBox.left
    dsimp
    push_cast
    apply div_le_div_of_nonneg_left v.le <;> nlinarith
  · unfold LBox.cost LBox.left
    dsimp
    push_cast
    linarith
  · have low := mul_le_mul_of_nonneg_left l v.le
    unfold LBox.hi LBox.lo LBox.left LBox.pr
    dsimp
    unfold LF at low ⊢
    rw [e] at low ⊢
    push_cast at low ⊢
    simp only [div_eq_mul_inv] at low ⊢
    linarith only [low]
  · have q : B.s / LA B.d ≤ 3 * B.pr := by
      unfold LBox.pr
      rw [← mul_div_assoc]
      have b := laBound h
      apply (div_le_div_iff₀ (by linarith : 0 < LA B.d) (by positivity)).mpr
      unfold LA
      nlinarith [mul_le_mul_of_nonneg_left (show (B.d:ℝ)*(B.d+1) ≤
        3 * ((B.d:ℝ)*(B.d-1)) by nlinarith) v.le]
    have id : 1 / (B.d:ℝ) - 1 / ((B.d:ℝ)+1) = 1 / ((B.d:ℝ)*(B.d+1)) := by
      have : 0 < (B.d:ℝ) := by linarith
      field_simp
      ring
    unfold LBox.lo LBox.right LBox.hi LBox.left LBox.pr
    dsimp
    unfold LF
    rw [e]
    push_cast
    have aux := mul_le_mul_of_nonneg_right q a.le
    unfold LBox.pr at aux
    have z := congrArg (fun x => B.s*x) id
    simp only [div_eq_mul_inv] at aux z ⊢
    linarith only [aux, z]

structure LCover {n : ℕ} (k : Fin n → ℕ) (N : ℕ) (y : ℝ) (B : Fin n → LBox) : Prop where
  ok : ∀ i, (B i).OK (k i) N
  bot : ∑ i, (B i).lo N ≤ y
  top : y ≤ ∑ i, (B i).hi (k i)
  wide : ∀ i j, (B i).pr * (LD (k j) - LD N) ≤ (B j).hi (k j) - (B j).lo N

theorem lchange {n : ℕ} (B : Fin n → LBox) (i : Fin n) (C : LBox)
    (f : Fin n → LBox → ℝ) :
    ∑ j, f j (Function.update B i C j) =
    (∑ j, f j (B j)) - f i (B i) + f i C := by
  let U := Finset.univ.erase i
  have e : (∑ j ∈ U, f j (Function.update B i C j)) = ∑ j ∈ U, f j (B j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have a := Finset.sum_erase_add _ (fun j => f j (Function.update B i C j)) (Finset.mem_univ i)
  have b := Finset.sum_erase_add _ (fun j => f j (B j)) (Finset.mem_univ i)
  rw [← a, ← b, Function.update_self, e]
  ring

/-- Refine a maximal priority coordinate. The other widths bridge its gap. -/
theorem lstep {n N : ℕ} {k : Fin n → ℕ} {y : ℝ} {B : Fin n → LBox}
    (hk : ∀ i, 2 ≤ k i) (hS : 1 + ((n:ℝ)+2)*LD N ≤ ∑ i, LD (k i))
    (o : LCover k N y B) (i : Fin n) (hm : ∀ j, (B j).pr ≤ (B i).pr) :
    ∃ T, LCover k N y T ∧
      (∑ j, (T j).cost N) + (B i).pr ≤ ∑ j, (B j).cost N := by
  let S := ∑ j, (B j).hi (k j)
  let R := ∑ j, (B j).lo N
  have top : y ≤ S := o.top
  have bot : R ≤ y := o.bot
  have d (j) := sub_nonneg.mpr (ldLe (hk j) ((o.ok j).low.trans (o.ok j).high))
  have put (C : LBox) (ok : C.OK (k i) N) (p : C.pr ≤ (B i).pr)
      (cost : C.cost N + (B i).pr ≤ (B i).cost N)
      (w : (B i).pr * (LD (k i) - LD N) ≤ C.hi (k i) - C.lo N)
      (lo : R - (B i).lo N + C.lo N ≤ y)
      (hi : y ≤ S - (B i).hi (k i) + C.hi (k i)) :
      ∃ T, LCover k N y T ∧
        (∑ j, (T j).cost N) + (B i).pr ≤ ∑ j, (B j).cost N := by
    refine ⟨Function.update B i C, ⟨?_,?_,?_,?_⟩,?_⟩
    · intro j
      by_cases e : j = i
      · subst j
        simpa using ok
      · rw [Function.update_of_ne e]
        exact o.ok j
    · rw [lchange B i C (fun _ b => b.lo N)]
      exact lo
    · rw [lchange B i C (fun j b => b.hi (k j))]
      exact hi
    · intro j l
      have le : (Function.update B i C j).pr ≤ (B i).pr := by
        by_cases e : j = i
        · subst j
          simpa using p
        · rw [Function.update_of_ne e]
          exact hm j
      apply (mul_le_mul_of_nonneg_right le (d l)).trans
      by_cases e : l = i
      · subst l
        simpa using w
      · rw [Function.update_of_ne e]
        exact o.wide i l
    · rw [lchange B i C (fun _ b => b.cost N)]
      linarith
  obtain ⟨ok, eq, p, cost, w, forced⟩ := LBox.split (o.ok i) (hk i)
  by_cases low : R - (B i).lo N + ((B i).right (k i)).lo N ≤ y
  · exact put _ ok p cost w low (by linarith only [eq,top])
  have lt : (B i).d < N := lt_of_le_of_ne (o.ok i).high (fun h => low (by rw [forced h]; linarith))
  obtain ⟨ok',p',cost',w',gap⟩ := LBox.more (o.ok i) (hk i) lt
  apply put _ ok' p' cost' w'
  · change R - (B i).lo N + (B i).lo N ≤ y
    linarith only [bot]
  · let U := Finset.univ.erase i
    have bridge := Finset.sum_le_sum (s := U) (fun j _ => o.wide i j)
    have erase (f : Fin n → ℝ) : ∑ j ∈ U, f j = (∑ j, f j) - f i := by
      exact eq_sub_of_add_eq (Finset.sum_erase_add _ f (Finset.mem_univ i))
    rw [← Finset.mul_sum, erase, erase, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bridge
    have big := mul_le_mul_of_nonneg_left hS (LBox.bounds (o.ok i) (hk i)).1.le
    unfold R S at *
    linarith only [bridge, big, low, gap]

/-- Near the infimum of total cost, the largest priority must be small.
The attainable lower endpoints then approximate the desired sum. -/
theorem lcoverSum {n N : ℕ} {k : Fin n → ℕ} {y : ℝ}
    (hn : 0 < n) (hk : ∀ i, 2 ≤ k i) (hN : ∀ i, k i ≤ N)
    (hS : 1 + ((n:ℝ)+2)*LD N ≤ ∑ i, LD (k i))
    (hy : (n:ℝ)*LD N ≤ y) (hu : y ≤ ∑ i, LD (k i)) :
    ∃ x : Fin n → ℝ, (∀ i, x i ∈ LK (k i) N) ∧ ∑ i, x i = y := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let B₀ : Fin n → LBox := fun i => ⟨0,1,k i⟩
  have ok (i) : (B₀ i).OK (k i) N := by
    refine ⟨le_rfl, hN i, zero_lt_one, ?_⟩
    intro x hx
    simpa [B₀] using hx
  have hi (i) : (B₀ i).hi (k i) = LD (k i) := by
    simp [LBox.hi, B₀, (ldFacts (hk i)).2.2.2]
  have orig : LCover k N y B₀ := by
    refine ⟨ok,?_,?_,?_⟩
    · simpa [LBox.lo, B₀] using hy
    · simpa only [hi] using hu
    · intro i j
      rw [hi]
      have a := (LBox.bounds (ok i) (hk i)).2.1
      simpa [LBox.lo, B₀] using
        mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (ldLe (hk j) (hN j)))
  let V : Set ℝ := {c | ∃ B, LCover k N y B ∧ (∑ j, (B j).cost N) = c}
  have ne : V.Nonempty := ⟨_,B₀,orig,rfl⟩
  have bd : BddBelow V := by
    refine ⟨0, ?_⟩
    rintro _ ⟨B,hB,rfl⟩
    exact Finset.sum_nonneg fun j _ =>
      (hB.ok j).pos.le.trans (LBox.bounds (hB.ok j) (hk j)).2.2.2.1
  let U : Set (Fin n → ℝ) := Set.univ.pi (fun i => LK (k i) N)
  let f : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i
  have hc : IsClosed (f '' U) := by
    have h : IsCompact U := isCompact_univ_pi fun i => lkCompact (hk i) (hN i)
    exact (h.image (show Continuous f by unfold f; fun_prop)).isClosed
  suffices y ∈ f '' U by
    obtain ⟨x,hx,e⟩ := this
    exact ⟨x,fun i => hx i (Set.mem_univ i),e⟩
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε he
  have hn' : 0 < N := lt_of_lt_of_le (by have := hk ⟨0,hn⟩; omega) (hN ⟨0,hn⟩)
  let M := (N:ℝ)*(N+1)
  have mp : 0 < M := by unfold M; positivity
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have hε : 0 < ε / ((n:ℝ)*M) := by positivity
  obtain ⟨_,⟨B,o,rfl⟩,near⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf V) hε)
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun j => (B j).pr)
    Finset.univ_nonempty
  obtain ⟨T,t,l⟩ := lstep hk hS o i (fun j => hm j (Finset.mem_univ j))
  have inf := csInf_le bd (show (∑ j, (T j).cost N) ∈ V from ⟨T,t,rfl⟩)
  have sm : (B i).pr < ε / ((n:ℝ)*M) := by linarith only [inf,l,near]
  have small := (lt_div_iff₀ (mul_pos np mp)).mp sm
  have width (j) : (B j).hi (k j) - (B j).lo N ≤ (B i).pr * M := by
    have h := LBox.bounds (o.ok j) (hk j)
    exact h.2.2.2.2.trans (h.2.2.1.trans
      (mul_le_mul_of_nonneg_right (hm j (Finset.mem_univ j)) mp.le))
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => width j)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at total
  refine ⟨_, ⟨fun j => (B j).lo N, ?_, rfl⟩, ?_⟩
  · intro j _
    exact subset_closure ((o.ok j).reach _ .base)
  · unfold f
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr o.bot)]
    linarith only [o.top, total, small]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn k hk hS r
  let S := ∑ i, LD (k i)
  change 1 < S at hS
  have pos : 0 < S - 1 := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*((n:ℝ)+2)/(S-1))
  let N := m + ∑ i, k i
  have hN (i) : k i ≤ N := by
    exact (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  have h2 : 2 ≤ N := (hk ⟨0,hn⟩).trans (hN _)
  have hnp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have l : 2*((n:ℝ)+2)/(S-1) < N := hm.trans_le (by exact_mod_cast Nat.le_add_right m (∑ i, k i))
  have b : 1 + ((n:ℝ)+2)*LD N ≤ S := by
    have z := (div_lt_iff₀ pos).mp l
    have t : ((n:ℝ)+2)*(2/N) < S-1 := by
      rw [← mul_div_assoc, div_lt_iff₀ hnp]
      linarith
    linarith [mul_le_mul_of_nonneg_left (ldFacts h2).2.2.1 (show 0 ≤ (n:ℝ)+2 by positivity)]
  let a := (n:ℝ)*LD N
  let z := ⌈a-r⌉
  have lo : a ≤ r + (z:ℝ) := by linarith [show a-r ≤ (z:ℝ) from Int.le_ceil _]
  have hi : r + (z:ℝ) ≤ S := by
    have h : (z:ℝ) < a-r+1 := Int.ceil_lt_add_one _
    unfold a at h
    linarith [(ldFacts h2).1]
  obtain ⟨x,hx,eq⟩ := lcoverSum hn hk hN b lo hi
  exact ⟨x, fun i => lkSeries (hk i) (hN i) ⟨x i,hx i⟩, z, eq⟩
