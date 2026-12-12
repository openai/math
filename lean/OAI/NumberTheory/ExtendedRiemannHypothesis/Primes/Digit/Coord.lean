module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

variable (K : Type*) [Field K] [NumberField K]

private def coords :
    ((K →+* ℂ) → ℂ) ≃L[ℂ] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ) :=
  (canonicalEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv

/-- A fixed cost for switching between integral coordinates and embeddings. -/
public def widthCoordCost : ℝ :=
  max ‖(coords K).toContinuousLinearMap‖ ‖(coords K).symm.toContinuousLinearMap‖ + 1

public lemma widthCoordCost_pos : 0 < widthCoordCost K := by
  unfold widthCoordCost
  positivity

variable {K}

private lemma coords_embedding (x : K) (i) :
    coords K (canonicalEmbedding K x) i = ((integralBasis K).repr x i : ℂ) :=
  canonicalEmbedding.integralBasis_repr_apply _ _ _

private lemma map_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E ≃L[ℂ] F)
    {x : E} {h C : ℝ} (hx : ‖x‖ ≤ Real.exp h) (hf : ‖f.toContinuousLinearMap‖ ≤ C) :
    ‖f x‖ ≤ Real.exp (h + C) := by
  rw [add_comm, Real.exp_add]
  refine (f.toContinuousLinearMap.le_opNorm x).trans ?_
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  exact mul_le_mul (hf.trans hC) hx (norm_nonneg _) (Real.exp_pos _).le

variable {h : ℝ}

private lemma coordK {x : K} (hx : WidthLE x h) (i) :
    |((integralBasis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  rw [← Complex.norm_ratCast, ← coords_embedding]
  apply (norm_le_pi_norm _ _).trans
  refine map_bound _ ?_ ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hx

public lemma widthLE_of_coordK {x : K}
    (hx : ∀ i, |((integralBasis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  suffices ‖canonicalEmbedding K x‖ ≤ Real.exp (h + widthCoordCost K) from
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mp this
  rw [← (coords K).symm_apply_apply (canonicalEmbedding K x)]
  refine map_bound _ ?_ ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [coords_embedding, Complex.norm_ratCast]
  exact hx i

variable {x : 𝓞 K}

/-- The cost from widths to integral coordinates. -/
public lemma WidthLE.coord (hx : WidthLE x h) (i) :
    |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp (h + widthCoordCost K) := by
  simpa [integralBasis_repr_apply] using coordK (hx.map (algebraMap _ K)) i

/-- The cost from integral coordinates to widths. -/
public lemma WidthLE.of_coord
    (hx : ∀ i, |((RingOfIntegers.basis K).repr x i : ℝ)| ≤ Real.exp h) :
    WidthLE x (h + widthCoordCost K) := by
  apply WidthLE.of_embedding
  suffices WidthLE (algebraMap _ K x) (h + widthCoordCost K) from this
  apply widthLE_of_coordK
  simpa [integralBasis_repr_apply] using hx

end OAI.NumberTheory.ExtendedRiemannHypothesis
