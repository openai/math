module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalSubgroups
public import Mathlib.Analysis.Matrix.PosDef
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Stab
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive forms: openness, compact averaging, compact
unitary group (via OAI.NumberTheory.Transcendence.MixedTate.Jets.Stab).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PositiveForms

open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]

lemma compact {H : Matrix n n ℂ} (h : H.PosDef) :
    IsCompact {g : GL n ℂ | g.valᴴ * H * g.val = H} :=
  OAI.NumberTheory.Transcendence.MixedTate.Jets.unitary_compact h

open scoped Matrix.Norms.Operator in
lemma open_pos {H : Matrix n n ℂ} (h : H.PosDef) :
    ∀ᶠ A in 𝓝 H, A.IsHermitian → A.PosDef := by
  have s : spectrum ℝ H ⊆ Ioi 0 := by
    rw [h.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact range_subset_iff.mpr h.eigenvalues_pos
  have w : ∀ᶠ A in 𝓝 H, spectrum ℝ A ⊆ Ioi 0 :=
    ((upperHemicontinuous_spectrum ℝ (Matrix n n ℂ)).upperHemicontinuousAt H _
      (isOpen_Ioi.mem_nhdsSet.mpr s)).mono fun _ => isOpen_Ioi.mem_nhdsSet.mp
  filter_upwards [w] with A hA ha
  rw [ha.spectrum_real_eq_range_eigenvalues] at hA
  exact ha.posDef_iff_eigenvalues_pos.mpr (range_subset_iff.mp hA)

open MeasureTheory
open scoped Matrix.Norms.Elementwise

lemma average (K : Subgroup (GL n ℂ)) (h : IsCompact (SetLike.coe K)) :
    ∃ H : Matrix n n ℂ, H.PosDef ∧ ∀ g ∈ K, g.valᴴ * H * g.val = H := by
  let := isCompact_iff_compactSpace.mp h
  borelize ↥K
  let f (x : K) := x⁻¹.val.valᴴ * x⁻¹.val.val
  have pos (x) : (f x).PosDef := by
    simpa only [mul_one] using (Matrix.PosDef.one.conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit x⁻¹.val.isUnit))
  have c : Continuous f := by unfold f; fun_prop
  have i := c.integrable_of_hasCompactSupport (μ := Measure.haar) (.of_compactSpace _)
  refine ⟨∫ x, f x ∂Measure.haar, posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩,?_⟩
  · let T := LinearMap.toContinuousLinearMap (show Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ from
      { toFun := conjTranspose
        map_add' := conjTranspose_add
        map_smul' := by simp })
    exact (T.integral_comp_comm i).symm.trans
      (integral_congr_ae (.of_forall fun x => (pos x).isHermitian.eq))
  · intro v hv
    let T := LinearMap.toContinuousLinearMap (show Matrix n n ℂ →ₗ[ℂ] ℂ from
      { toFun := fun H => star v ⬝ᵥ H *ᵥ v
        map_add' := by simp [add_mulVec]
        map_smul' := by simp [smul_mulVec] })
    change 0 < T _
    refine lt_of_lt_of_eq ?_ (T.integral_comp_comm i)
    have p (x) : 0 < T (f x) := (pos x).dotProduct_mulVec_pos hv
    refine lt_of_le_of_ne (integral_nonneg fun x => (p x).le) ?_
    have tc := T.continuous.comp c
    have cr := Complex.continuous_re.comp tc
    apply ne_of_apply_ne Complex.re
    rw [Complex.zero_re]
    refine ne_of_ne_of_eq ?_ (integral_re (tc.integrable_of_hasCompactSupport (.of_compactSpace _)))
    exact (integral_pos_of_integrable_nonneg_nonzero cr
      (cr.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun x => (Complex.pos_iff.mp (p x)).1.le) (Complex.pos_iff.mp (p 1)).1.ne').ne
  · intro g hg
    let T := LinearMap.toContinuousLinearMap (show Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ from
      { toFun := fun H => g.valᴴ * H * g.val
        map_add' := by simp [mul_add,add_mul]
        map_smul' := by simp })
    refine (T.integral_comp_comm i).symm.trans (Eq.trans ?_
      (integral_mul_left_eq_self f (⟨g,hg⟩ : K)⁻¹))
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change g.valᴴ * f x * g.val = _
    unfold f
    beta_reduce
    rw [_root_.mul_inv_rev,inv_inv]
    simp [mul_assoc]
