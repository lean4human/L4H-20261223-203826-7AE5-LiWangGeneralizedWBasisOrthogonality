import Mathlib

abbrev LiWangW_Label (n : ℕ) := Fin n → Bool

def LiWangW_flip {n : ℕ} (j : Fin n) (x : LiWangW_Label n) : LiWangW_Label n :=
  fun i => if i = j then !(x i) else x i

def LiWangW_prefix {n : ℕ} (j : Fin n) (x : LiWangW_Label n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < j ∧ x i = true).card

noncomputable def LiWangW_column {n : ℕ} (x y : LiWangW_Label n) : ℂ :=
  ∑ j : Fin n, if y = LiWangW_flip j x then (-1 : ℂ) ^ LiWangW_prefix j x else 0

/-- Li–Wang Lemma 3 orthogonality, with the printed column scale retained. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (x y : LiWangW_Label n),
    (∑ a : LiWangW_Label n, LiWangW_column a x * star (LiWangW_column a y)) =
      if x = y then (n : ℂ) else 0

