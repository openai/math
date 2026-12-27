module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
Kronecker elementary vector lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Matrix
open scoped Kronecker

variable {R : Type*} [CommSemiring R]
variable {ι ι' κ κ' : Type*}

/-- Bilinear Kronecker product of vectors. -/
def kronVec : (ι → R) →ₗ[R] (κ → R) →ₗ[R] (ι × κ → R) := by
  refine LinearMap.mk₂ R (fun x y i => x i.1 * y i.2) ?_ ?_ ?_ ?_
  · intros; ext; simp [add_mul]
  · intros; ext; simp [mul_assoc]
  · intros; ext; simp [mul_add]
  · intros; ext; simp [mul_left_comm]

lemma kronVec_apply (x : ι → R) (y : κ → R) (i : ι × κ) :
    kronVec x y i = x i.1 * y i.2 := rfl

lemma kronVec_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (x y : R) :
    kronVec (Pi.single i x) (Pi.single j y) = Pi.single (i, j) (x * y) := by
  ext ⟨i',j'⟩
  by_cases hi : i' = i <;> by_cases hj : j' = j <;>
    simp [kronVec_apply, hi, hj]

lemma star_kronVec [StarMul R] (x : ι → R) (y : κ → R) :
    star (kronVec x y) = kronVec (star x) (star y) := by
  ext
  simp [kronVec_apply]

lemma kronecker_col (A : Matrix ι' ι R) (B : Matrix κ' κ R) (i : ι × κ) :
    (A ⊗ₖ B).col i = kronVec (A.col i.1) (B.col i.2) := rfl

lemma kronVec_ne_zero [NoZeroDivisors R] {x : ι → R} {y : κ → R}
    (hx : x ≠ 0) (hy : y ≠ 0) : kronVec x y ≠ 0 := by
  have : ∃ i, x i ≠ 0 := not_forall.mp (fun h => hx (funext h))
  obtain ⟨i, hi⟩ := this
  have : ∃ j, y j ≠ 0 := not_forall.mp (fun h => hy (funext h))
  obtain ⟨j, hj⟩ := this
  exact fun h => mul_ne_zero hi hj (congrFun h (i,j))

lemma kronVec_mem_of_span {s : Set (ι → R)} {t : Set (κ → R)}
    {S : Submodule R (ι × κ → R)} {x : ι → R} {y : κ → R}
    (hx : x ∈ Submodule.span R s) (hy : y ∈ Submodule.span R t)
    (h : ∀ v ∈ s, ∀ w ∈ t, kronVec v w ∈ S) :
    kronVec x y ∈ S := by
  suffices H : Submodule.span R s ≤ S.comap (kronVec.flip y) from H hx
  apply Submodule.span_le.mpr
  intro v hv
  have H : Submodule.span R t ≤ S.comap (kronVec v) :=
    Submodule.span_le.mpr fun w hw => h v hv w hw
  exact H hy

variable [Fintype ι] [Fintype κ]

lemma dot_kronVec (x x' : ι → R) (y y' : κ → R) :
    kronVec x y ⬝ᵥ kronVec x' y' = (x ⬝ᵥ x') * (y ⬝ᵥ y') := by
  simp only [dotProduct, Fintype.sum_prod_type, kronVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm ..

lemma mulVec_kronVec (A : Matrix ι' ι R) (B : Matrix κ' κ R) (x : ι → R) (y : κ → R) :
    (A ⊗ₖ B) *ᵥ kronVec x y = kronVec (A *ᵥ x) (B *ᵥ y) := by
  ext ⟨i,j⟩
  exact dot_kronVec (A i) x (B j) y

lemma top_of_kronVec {S : Submodule R (ι × κ → R)}
    (h : ∀ (x : ι → R) (y : κ → R), kronVec x y ∈ S) : S = ⊤ := by
  classical
  apply top_unique
  intro v _
  rw [← Finset.univ_sum_single v]
  apply Submodule.sum_mem
  rintro ⟨i,j⟩ -
  rw [← mul_one (v (i,j)), ← kronVec_single]
  exact h _ _

/-- Pure tensors of spanning sets span. -/
lemma span_kronVec {s : Set (ι → R)} {t : Set (κ → R)}
    (hs : Submodule.span R s = ⊤) (ht : Submodule.span R t = ⊤)
    {S : Submodule R (ι × κ → R)} (h : ∀ x ∈ s, ∀ y ∈ t, kronVec x y ∈ S) :
    S = ⊤ :=
  top_of_kronVec fun _ _ => kronVec_mem_of_span (by simp [hs]) (by simp [ht]) h

variable [DecidableEq ι] [DecidableEq κ]

/-- Multiplicative Kronecker product. -/
def kronHom : Matrix ι ι R × Matrix κ κ R →* Matrix (ι × κ) (ι × κ) R where
  toFun p := p.1 ⊗ₖ p.2
  map_one' := one_kronecker_one
  map_mul' _ _ := mul_kronecker_mul ..

lemma pow_kronecker (A : Matrix ι ι R) (B : Matrix κ κ R) (n : ℕ) :
    (A ⊗ₖ B) ^ n = (A ^ n) ⊗ₖ (B ^ n) :=
  (map_pow kronHom (A,B) n).symm

lemma unit_kronecker {A : Matrix ι ι R} {B : Matrix κ κ R}
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (A ⊗ₖ B) :=
  (show IsUnit (A,B) from Prod.isUnit_iff.mpr ⟨hA,hB⟩).map kronHom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
