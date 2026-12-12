module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames

/-!
# Connection matrices: frame criterion for transversality
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags Matrix
open scoped Kronecker
variable {R S : Type} [CommRing R] [CommRing S]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable [Algebra ℚ R] [Algebra ℚ S]

variable (D : Derivation ℚ R R) (A : Matrix I I R) (g : GL I R)

/-- Connection matrix in the basis g. -/
def mount : Matrix I I R := (g⁻¹).val * (A * g.val + g.val.map D)

lemma mul_mount : g.val * mount D A g = A * g.val + g.val.map D := by
  rw [mount, ← mul_assoc, Units.mul_inv, one_mul]

lemma cov_mount (v) :
    cov D A (g.val *ᵥ v) = g.val *ᵥ cov D (mount D A g) v :=
  cov_mulVec (mul_mount D A g).symm v

lemma mount_zero : mount D 0 g = (g⁻¹).val * g.val.map D := by simp [mount]

lemma mount_one : mount D A 1 = A := by
  have h : (1 : Matrix I I R).map D = 0 :=
    Matrix.ext fun i j => by by_cases h : i = j <;> simp [h]
  simp [mount,h]

lemma map_mount (φ : R →+* S) (E : Derivation ℚ S S) (he : ∀ x, E (φ x) = φ (D x)) :
    (mount D A g).map φ = mount E (A.map φ) (g.map φ) := by
  have h : (g.val.map D).map φ = (g.map φ).val.map E :=
    Matrix.ext fun i j => (he _).symm
  rw [mount, Matrix.map_mul, Matrix.map_add, Matrix.map_mul, h, mount, ← map_inv]
  · rfl
  · exact _root_.map_add φ

lemma griff_framed (p : I → ℤ) :
    (framed g.val p).Griff (cov D A) ↔
      ∀ i j, p i < p j - 1 → mount D A g i j = 0 := by
  constructor
  · intro h i j hij
    have e := h (p j) (g.val *ᵥ Pi.single j 1)
      ((mem_framed_mulVec g).mpr (fun k hk => Pi.single_eq_of_ne (by rintro rfl; omega) _))
    rw [cov_mount, mem_framed_mulVec, cov_apply] at e
    have hne : i ≠ j := by rintro rfl; omega
    simpa [hne] using e i hij
  · intro h n v hv
    obtain ⟨x,hx,rfl⟩ := mem_framed.mp hv
    rw [cov_mount, mem_framed_mulVec, cov_apply]
    intro i hi
    rw [Pi.add_apply, Function.comp_apply, hx i (by omega), map_zero, zero_add]

    unfold mulVec dotProduct
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : p j < n
    · rw [hx j hj, mul_zero]
    · exact mul_eq_zero_of_left (h i j (by omega)) _

lemma griff_map_framed (φ : R →+* S) (E : Derivation ℚ S S)
    (he : ∀ x, E (φ x) = φ (D x)) (hi : Function.Injective φ) (p : I → ℤ) :
    (framed (g.val.map φ) p).Griff (cov E (A.map φ)) ↔
    (framed g.val p).Griff (cov D A) := by
  change (framed (g.map φ).val p).Griff _ ↔ _
  rw [griff_framed, griff_framed, ← map_mount D A g φ E he]
  simp only [Matrix.map_apply, map_eq_zero_iff φ hi]

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
