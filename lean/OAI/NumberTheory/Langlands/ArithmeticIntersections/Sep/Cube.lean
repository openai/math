module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-!
# Small vectors via a cube
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open MeasureTheory Matrix Module
open scoped Classical Pointwise

set_option autoImplicit false

variable {n : Type} [Fintype n]

lemma real_cube (f : (n → ℝ) →ₗ[ℝ] (n → ℝ))
    (hf : LinearMap.det f ≠ 0) (hlt : |LinearMap.det f| < 1) :
    ∃ x : n → ℝ, x ≠ 0 ∧ (∀ i, ∃ z : ℤ, (z : ℝ) = x i) ∧ ∀ i, |f x i| ≤ 1 := by
  let b := Pi.basisFun ℝ n
  let D := ZSpan.fundamentalDomain b
  have hv : volume D = 1 := by
    simp [D, b, ZSpan.fundamentalDomain_pi_basisFun, volume_pi_pi]
  have hm : MeasurableSet (f ⁻¹' D) :=
    (ZSpan.fundamentalDomain_measurableSet b).preimage
      f.continuous_of_finiteDimensional.measurable
  have hlarge : volume D < volume (f ⁻¹' D) := by
    rw [Measure.addHaar_preimage_linearMap _ hf, hv, mul_one, abs_inv]
    apply (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).mpr
    simpa using (one_lt_inv₀ (abs_pos.mpr hf)).mpr hlt
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, y, hxy, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain' b volume) hm.nullMeasurableSet hlarge
  obtain ⟨_, ⟨a, ha, rfl⟩, ⟨c, hc, e⟩⟩ := Set.not_disjoint_iff.mp h
  refine ⟨x.val - y.val, sub_ne_zero.mpr (Subtype.val_injective.ne hxy), ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ (x.val - y.val)).mp (x - y).property i
    exact ⟨z, by simpa [b] using hz⟩
  · change y.val + c = x.val + a at e
    rw [show x.val - y.val = c - a from by rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using e.symm,
      map_sub]
    simp only [D, b, ZSpan.fundamentalDomain_pi_basisFun, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_Ico] at ha hc
    intro i
    rw [Pi.sub_apply, abs_le]
    obtain ⟨_, _⟩ := ha i
    obtain ⟨_, _⟩ := hc i
    constructor <;> linarith

set_option backward.isDefEq.respectTransparency.types false in
/-- A nonsingular complex matrix of determinant modulus less than one
takes some nonzero Gaussian integral row into the complex box of radius two. -/
public lemma complex_cube [DecidableEq n] (A : Matrix n n ℂ)
    (ha : A.det ≠ 0) (hlt : ‖A.det‖ < 1) :
    ∃ a b : n → ℤ,
      let z := fun i ↦ (a i : ℂ) + Complex.I * b i
      z ≠ 0 ∧ ∀ i, ‖(z ᵥ* A) i‖ ≤ 2 := by
  let e : (n → ℂ) ≃ₗ[ℝ] (n ⊕ n → ℝ) := {
    toFun := fun z ↦ Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
    invFun := fun x i ↦ ⟨x (.inl i), x (.inr i)⟩
    left_inv := by intro; rfl
    right_inv := by intro; ext (i|i) <;> rfl
    map_add' := by intros; ext (i|i) <;> rfl
    map_smul' := by intros; ext (i|i) <;> simp }
  let f := e.toLinearMap ∘ₗ ((toLin' Aᵀ).restrictScalars ℝ) ∘ₗ e.symm.toLinearMap
  have hd : LinearMap.det f = ‖A.det‖ ^ 2 := by
    unfold f
    rw [LinearMap.det_conj, LinearMap.det_restrictScalars, LinearMap.det_toLin', det_transpose,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  obtain ⟨x, hx, hint, h⟩ := real_cube f
    (by rw [hd]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha))
    (by rw [hd, abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg A.det])
  choose r hr using hint
  refine ⟨fun i ↦ r (.inl i), fun i ↦ r (.inr i), ?_⟩
  intro z
  have hz : z = e.symm x := by
    funext i
    apply Complex.ext
    · simpa [z, e] using hr (.inl i)
    · simpa [z, e] using hr (.inr i)
  rw [hz]
  refine ⟨by simpa using hx, fun i ↦ ?_⟩
  rw [← mulVec_transpose]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add (h (.inl i)) (h (.inr i))).trans (by norm_num)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
