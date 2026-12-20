module
public import OAI.NumberTheory.BSD.C11.B.Patch

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Quaternion Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10

open QHerm

namespace Tally

variable {ι : Type} [Fintype ι]

/-- Eight real coordinates. -/
abbrev Bit := Bool × Fin 4

/-- Coordinate functional within a pair. -/
def bit (i : ι) (s : Bit) : QCol (ι × Bool) →ₗ[ℝ] ℝ where
  toFun x := ⟪qb s.2, x (i,s.1) ()⟫
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := real_inner_smul_right _ _ _

def moment (s t : Bit) : QCol (ι × Bool) →ₗ[ℝ] QCol (ι × Bool) →ₗ[ℝ] ℝ :=
  ∑ i, (LinearMap.mul ℝ ℝ).compl₁₂ (bit i s) (bit i t)

lemma moment_apply (s t : Bit) (x y : QCol (ι × Bool)) :
    moment s t x y = ∑ i, bit i s x * bit i t y := by
  simp [moment]

def reEntry (i j : ι) : QHerm ι →ₗ[ℝ] ℝ where
  toFun X := (X i j).re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mass (i : ι) : QHerm (ι × Bool) →ₗ[ℝ] ℝ :=
  ∑ b, reEntry (i,b) (i,b)

/-- Diagonal correction: sum on pairs of products of squared norms. -/
def diagCost : Biform (ι × Bool) :=
  ∑ i, (LinearMap.mul ℝ ℝ).compl₁₂ (mass i) (mass i)

set_option backward.isDefEq.respectTransparency false in
lemma diagCost_apply (X Y : QHerm (ι × Bool)) :
    diagCost X Y = ∑ i, (∑ b, X.diag (i,b)) * ∑ b, Y.diag (i,b) := by
  simp [diagCost, mass, reEntry, diag, add_mul]

lemma diagCost_symm (X Y : QHerm (ι × Bool)) : diagCost X Y = diagCost Y X := by
  simp only [diagCost_apply, mul_comm]

lemma diagCost_rankOne (x y : QCol (ι × Bool)) :
    diagCost (rankOne x) (rankOne y) =
      ∑ i, (∑ b, ‖x (i,b) ()‖ ^ 2) * ∑ b, ‖y (i,b) ()‖ ^ 2 := by
  simp only [diagCost_apply, diag, rankOne_m, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.conjTranspose_apply, ← Quaternion.inner_def, real_inner_self_eq_norm_sq]

/-- Squared moment correction for sides b,c. -/
def square (b c : Bool) : Biform (ι × Bool) :=
  ∑ i, ∑ j, (LinearMap.mul ℝ ℝ).compl₁₂ (reEntry (i,b) (j,b)) (reEntry (i,c) (j,c))

set_option backward.isDefEq.respectTransparency false in
lemma square_apply (b c : Bool) (X Y : QHerm (ι × Bool)) :
    square b c X Y = ∑ i, ∑ j, (X (i,b) (j,b)).re * (Y (i,c) (j,c)).re := by
  simp [square, reEntry]

lemma square_symm (b c : Bool) (X Y : QHerm (ι × Bool)) :
    square b c X Y = square c b Y X := by simp only [square_apply, mul_comm]

lemma square_rankOne (b c : Bool) (x y : QCol (ι × Bool)) :
    square b c (rankOne x) (rankOne y) =
      ∑ i, ∑ j, ⟪x (i,b) (), x (j,b) ()⟫ * ⟪y (i,c) (), y (j,c) ()⟫ := by
  simp only [square_apply, rankOne_m, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.conjTranspose_apply, Quaternion.inner_def]

lemma sum4_comm {A B C D M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid M] (f : A → B → C → D → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (x : A × B) (y : C × D) => f x.1 x.2 y.1 y.2))

omit [Fintype ι] in
lemma bit_inner (b : Bool) (x : QCol (ι × Bool)) (i j : ι) :
    ∑ s, bit i (b,s) x * bit j (b,s) x = ⟪x (i,b) (), x (j,b) ()⟫ := by
  rw [← qb.sum_inner_mul_inner (x (i,b) ()) (x (j,b) ())]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← real_inner_comm (x (i,b) ())]
  rfl

lemma square_moment (b c : Bool) (x y : QCol (ι × Bool)) :
    square b c (rankOne x) (rankOne y) =
      ∑ s, ∑ t, moment (b,s) (c,t) x y ^ 2 := by
  simp only [square_rankOne, ← bit_inner, moment_apply, sq, Finset.sum_mul_sum]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma square_factor (b c : Bool) (x y : QCol (ι × Bool)) (u v : ι → ℝ) (p q : ℍ)
    (hx : ∀ i, x (i,b) () = u i • p) (hy : ∀ i, y (i,c) () = v i • q) :
    square b c (rankOne x) (rankOne y) =
      (∑ i, u i * v i)^2 * (‖p‖ ^ 2 * ‖q‖ ^ 2) := by
  rw [square_rankOne, sq (∑ i, u i * v i), Finset.sum_mul_sum]
  simp only [hx, hy, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Our correction: diagonal plus the two cross-side squared moments. -/
def debit : Biform (ι × Bool) :=
  diagCost + square false true + square true false

lemma debit_apply (X Y : QHerm (ι × Bool)) :
    debit X Y = diagCost X Y + square false true X Y + square true false X Y := rfl

lemma debit_symm (X Y : QHerm (ι × Bool)) : debit X Y = debit Y X := by
  rw [debit_apply, debit_apply, diagCost_symm, square_symm false true X Y,
    square_symm true false X Y, add_right_comm]

end Tally

namespace Schedule

variable {pos row : Type} [Fintype pos] [DecidableEq pos]
variable (S : Schedule pos row) (a ε : ℝ) (q : QHerm Bool)

def correct : Biform (pos × Bool) :=
  S.wt.avg fun r =>
    contract a (S.mu q r - S.center q) -
      ε • Biform.liftSub (S.reordering r) Tally.debit

lemma correct_apply (X Y : QHerm (pos × Bool)) :
    S.correct a ε q X Y =
      S.wt.avg (fun r =>
        contract a (S.mu q r - S.center q) X Y -
          ε * Tally.debit (X.submatrix (S.reordering r))
                          (Y.submatrix (S.reordering r))) := by
  simp [correct, StrongArtin.Marked.Law.avg, Biform.liftSub_apply]

lemma correct_symm (X Y : QHerm (pos × Bool)) :
    S.correct a ε q X Y = S.correct a ε q Y X := by
  simp only [correct_apply, contract_symm, Tally.debit_symm]

end Schedule
end OAI.NumberTheory.BSD.C10
