module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Tangent directions at the node of a Weierstrass cubic

When $\Delta=0$ and $c_4\ne0$, the roots of the quadratic
polynomial used in Mathlib’s split multiplicative reduction criterion
are the slopes of the two tangent lines at the node. We show how a
change of Weierstrass coordinates transforms this polynomial. Its
splitting is independent of the choice of coordinates.
-/

namespace OAI.AlgebraicGeometry.EllipticCurve.Singular

@[expose] public noncomputable section

open _root_.WeierstrassCurve Polynomial

section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Tangent cone polynomial detecting split multiplicative reduction. -/
def tangentPolynomial (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

theorem tangentPolynomial_map (W : WeierstrassCurve R) (i : R →+* S) :
    tangentPolynomial (W.map i) = (tangentPolynomial W).map i := by
  simp [tangentPolynomial, map_ofNat]

/-- Slope in the new coordinates of a line of slope $r$ in the old coordinates. -/
def transformedSlope (v : VariableChange R) (r : R) : R :=
  (v.u⁻¹ : Rˣ) * (r - v.s)

theorem eval_tangentPolynomial_transformedSlope (W : WeierstrassCurve R) (v : VariableChange R)
    (r : R) :
    (tangentPolynomial (v • W)).eval (transformedSlope v r) =
      ((v.u⁻¹ : Rˣ) : R) ^ 6 * (tangentPolynomial W).eval r := by
  simp only [tangentPolynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    transformedSlope, variableChange_c₄, variableChange_a₁, variableChange_a₂,
    variableChange_b₆, variableChange_b₄, variableChange_b₂]
  unfold c₄
  ring

@[simp] theorem transformedSlope_one
    (r : R) : transformedSlope 1 r = r := by simp [transformedSlope, VariableChange.one_def]

theorem transformedSlope_mul (v w : VariableChange R) (r : R) :
    transformedSlope (v * w) r = transformedSlope v (transformedSlope w r) := by
  simp only [transformedSlope, VariableChange.mul_def, mul_inv_rev, Units.val_mul]
  linear_combination -((v.u⁻¹ : Rˣ).val * v.s) * w.u.inv_mul

theorem transformedSlope_map (v : VariableChange R) (i : R →+* S) (r : R) :
    transformedSlope (v.map i) (i r) = i (transformedSlope v r) := by
  rw [transformedSlope, transformedSlope, map_mul, map_sub]
  rfl

theorem bijective_transformedSlope (v : VariableChange R) :
    Function.Bijective (transformedSlope v) :=
  Function.bijective_iff_has_inverse.mpr ⟨transformedSlope v⁻¹,
    fun _ => by rw [← transformedSlope_mul, inv_mul_cancel, transformedSlope_one],
    fun _ => by rw [← transformedSlope_mul, mul_inv_cancel, transformedSlope_one]⟩

end

section
variable {k : Type*} [Field k] (W : WeierstrassCurve k)

theorem splits_tangentPolynomial_iff (h : W.c₄ ≠ 0) :
    (tangentPolynomial W).Splits ↔ ∃ r, (tangentPolynomial W).eval r = 0 := by
  have hd : (tangentPolynomial W).natDegree = 2 := by
    rw [tangentPolynomial, sub_eq_add_neg, ← map_neg]
    exact natDegree_quadratic h
  exact ⟨fun hs => hs.exists_eval_eq_zero (by
    intro hz
    rw [natDegree, hz] at hd
    contradiction), fun ⟨_, h'⟩ => .of_natDegree_eq_two hd h'⟩

theorem splits_tangentPolynomial_of_c₄_eq_zero (h : W.c₄ = 0) :
    (tangentPolynomial W).Splits := by
  simp only [tangentPolynomial, h, mul_zero, add_zero, map_zero, zero_mul, zero_sub,
    ← map_neg]
  exact Polynomial.Splits.C _

@[simp] theorem splits_tangentPolynomial_smul (c : VariableChange k) :
    (tangentPolynomial (c • W)).Splits ↔ (tangentPolynomial W).Splits := by
  by_cases h : W.c₄ = 0
  · have h' : (c • W).c₄ = 0 := by rw [variableChange_c₄, h, mul_zero]
    exact iff_of_true (splits_tangentPolynomial_of_c₄_eq_zero _ h')
      (splits_tangentPolynomial_of_c₄_eq_zero W h)
  have h' : (c • W).c₄ ≠ 0 := by simpa [variableChange_c₄] using h
  rw [splits_tangentPolynomial_iff _ h', splits_tangentPolynomial_iff _ h,
    (bijective_transformedSlope c).surjective.exists]
  simp [eval_tangentPolynomial_transformedSlope]

@[simp] theorem splits_tangentPolynomial_map_equiv {k' : Type*} [Field k']
    (i : k ≃+* k') :
    (tangentPolynomial (W.map (i : k →+* k'))).Splits ↔ (tangentPolynomial W).Splits := by
  rw [tangentPolynomial_map]
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have := h.map i.symm.toRingHom
  have e : i.symm.toRingHom.comp (i : k →+* k') = RingHom.id k :=
    RingEquiv.symm_toRingHom_comp_toRingHom _
  rwa [Polynomial.map_map, e, Polynomial.map_id] at this

end

end

end OAI.AlgebraicGeometry.EllipticCurve.Singular
