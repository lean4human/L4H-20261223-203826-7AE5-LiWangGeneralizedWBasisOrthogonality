import Target

theorem LW.inv {n : ℕ} (i : Fin n) (x : LiWangW_Label n) :
    LiWangW_flip i (LiWangW_flip i x) = x := by
  funext a
  by_cases h : a = i <;> simp [LiWangW_flip, h]

theorem LW.comm {n : ℕ} (i j : Fin n) (x : LiWangW_Label n) :
    LiWangW_flip i (LiWangW_flip j x) = LiWangW_flip j (LiWangW_flip i x) := by
  funext a
  by_cases h : a = i <;> by_cases g : a = j <;> simp [LiWangW_flip, h, g] <;> grind

noncomputable def LW.s {n : ℕ} (i : Fin n) (x : LiWangW_Label n) : ℂ :=
  (-1 : ℂ) ^ LiWangW_prefix i x

theorem LW.same {n : ℕ} (i j : Fin n) (x : LiWangW_Label n) (h : j ≤ i) :
    LW.s j (LiWangW_flip i x) = LW.s j x := by
  unfold LW.s LiWangW_prefix
  congr 2
  ext a
  by_cases e : a = i
  · subst a
    simp [not_lt.mpr h]
  · simp [LiWangW_flip, e]

theorem LW.change {n : ℕ} (i j : Fin n) (x : LiWangW_Label n) (h : i < j) :
    LW.s j (LiWangW_flip i x) = -LW.s j x := by
  have aux (z : LiWangW_Label n) (hz : z i = false) :
      LW.s j (LiWangW_flip i z) = -LW.s j z := by
    let A := Finset.univ.filter fun a : Fin n => a < j ∧ z a = true
    have e : (Finset.univ.filter fun a : Fin n => a < j ∧ LiWangW_flip i z a = true) =
        insert i A := by
      ext a
      by_cases d : a = i
      · subst a
        simp [LiWangW_flip, hz, h]
      · simp [LiWangW_flip, A, d]
    have ni : i ∉ A := by simp [A,hz]
    unfold LW.s LiWangW_prefix
    rw [e, Finset.card_insert_of_notMem ni, pow_succ, mul_neg_one]
  cases he : x i with
  | false => exact aux x he
  | true =>
    have e := aux (LiWangW_flip i x) (by simp [LiWangW_flip,he])
    rw [LW.inv] at e
    exact neg_eq_iff_eq_neg.mp e.symm

noncomputable def LW.term {n : ℕ} (x y : LiWangW_Label n) (i j : Fin n) : ℂ :=
  if y = LiWangW_flip j (LiWangW_flip i x) then
    LW.s i x * LW.s j (LiWangW_flip i x) else 0

theorem LW.swap {n : ℕ} (x y : LiWangW_Label n) (i j : Fin n) (h : i < j) :
    LW.term x y i j = - LW.term x y j i := by
  unfold LW.term
  rw [LW.comm j i, LW.change i j x h, LW.same j i x h.le]
  split <;> ring

theorem LW.prefix_self {n : ℕ} (i : Fin n) (x : LiWangW_Label n) :
    LiWangW_prefix i (LiWangW_flip i x) = LiWangW_prefix i x := by
  unfold LiWangW_prefix
  congr 1
  ext a
  by_cases h : a = i <;> simp [LiWangW_flip, h]

theorem LW.column_term {n : ℕ} (a x : LiWangW_Label n) (i : Fin n) :
    (if x = LiWangW_flip i a then (-1 : ℂ) ^ LiWangW_prefix i a else 0) =
    (if a = LiWangW_flip i x then LW.s i x else 0) := by
  by_cases h : x = LiWangW_flip i a
  · have ha : a = LiWangW_flip i x := by rw [h, LW.inv]
    rw [ite_eq_left h, ite_eq_left ha, LW.s, ha, LW.prefix_self]
  · have ha : ¬ a = LiWangW_flip i x := by
      intro ha
      apply h
      rw [ha, LW.inv]
    rw [ite_eq_right h, ite_eq_right ha]

theorem LW.column_eq {n : ℕ} (a x : LiWangW_Label n) :
    LiWangW_column a x =
      ∑ i : Fin n, if a = LiWangW_flip i x then LW.s i x else 0 := by
  unfold LiWangW_column
  apply Finset.sum_congr rfl
  intro i hi
  exact LW.column_term a x i

theorem LW.expand {n : ℕ} (x y : LiWangW_Label n) :
    (∑ a : LiWangW_Label n, LiWangW_column a x * star (LiWangW_column a y)) =
    ∑ i : Fin n, ∑ j : Fin n, LW.term x y i j := by
  simp_rw [LW.column_eq _ x, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold LiWangW_column
  rw [star_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold LW.term LW.s
  split <;> simp_all

theorem LW.diag {n : ℕ} (x y : LiWangW_Label n) (i : Fin n) :
    LW.term x y i i = if x = y then 1 else 0 := by
  unfold LW.term
  rw [LW.inv, LW.same i i x le_rfl]
  unfold LW.s
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp only [eq_comm (a := y)]

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ x y
  rw [LW.expand]
  let t := LW.term x y
  have double : (∑ i, ∑ j, t i j) + (∑ i, ∑ j, t i j) =
      ∑ i, ∑ j, (t i j + t j i) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  have each (i : Fin n) : (∑ j, (t i j + t j i)) = 2 * (if x = y then (1:ℂ) else 0) := by
    rw [Finset.sum_eq_single i]
    · rw [two_mul, show t i i = _ from LW.diag x y i]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [show t j i = -t i j from LW.swap x y j i h, add_neg_cancel]
      · rw [show t i j = -t j i from LW.swap x y i j h, neg_add_cancel]
    · simp
  simp_rw [each] at double
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [two_mul, double]
  by_cases h : x = y <;> simp [h]
  ring
