module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalPotential

/-!
# Multipoles of the Leray projector

Paper II. To read interior coefficients of `cLeray m`, pair `m`
with exterior modes. To read exterior coefficients, pair with regular
modes. Both use the same nondegenerate form.
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Harmonic

@[expose] public noncomputable section
namespace SolidHarmonic

open AsymptoticField
open scoped FastNormed FastVector FastRealJet FastCol FastVJet

namespace VJet

namespace Moment

/-- Exterior factor for the projected ball test of velocity degree k. -/
def factor (k : ℕ) : ℝ :=
  -(k + 1 : ℝ) * ∫ r in (0 : ℝ)..1, Real.smoothTransition (1 - 2 * r ^ 2) * r ^ (2 * (k + 1))

def pairing (k : ℕ) : Solid (k + 1) →L[ℝ] Solid (k + 1) →L[ℝ] ℝ :=
  (factor k)⁻¹ • Gram.op ballWeight Solid.gradL

end Moment

variable {d : ℕ}

def form : VJet d →L[ℝ] VJet d →L[ℝ] ℝ :=
  ∑ i : Fin (d + 1), (Moment.pairing i).bilinearComp (.proj i) (.proj i)

variable [Scale]

def cform : Col (VJet d) →L[𝓡] Col (VJet d) →L[𝓡] 𝓡 :=
  (actCLM _ _).comp (actCLM _ _ (fixed form))

theorem represents_cform {p' q' : RepresentativeSequence (VJet d)} {p q : Col (VJet d)}
    (hp : Represents p' p) (hq : Represents q' q) :
    Represents (fun i => form (p' i) (q' i)) (cform p q) :=
  ((represents_fixed form).actCLM (Col _) hp).actCLM _ hq

theorem norm_cform_le (j k : Col (VJet d)) : ‖cform j k‖ ≤ ‖j‖ * ‖k‖ := by
  refine (norm_actCLM_le 𝓡 _ k).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_actCLM_le _ _ j).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_fixed_le _)

end VJet

open VJet

class HarmMomentTheory : Prop where
  /-- Standard jets detect the norm, a quantitative nondegeneracy. -/
  exists_norm_cform [Scale] {d} (q : Col (VJet d)) : ∃ p, ‖cform (fixed p) q‖ = ‖q‖

  cin_form [Scale] {m : AsymptoticVector3 → AsymptoticVector3}
    (hm : Regular m) (hc : BoundedSupport m)
      {r R : 𝓡} (hr : 0 < r) (hR : 0 < R)
      {o : AsymptoticVector3} (hs : ∀ y, m y ≠ 0 → ‖r‖ < ‖y - o‖)
      {d} (j : Col (VJet d)) :
    cform j (cin d r R (fun x => NearlyInternal.cLeray m (o + x))) =
      R⁻¹ ^ 3 * spaceIntegral (fun y => dotProduct (couter j (R⁻¹ • (y - o))) (m y))

  cout_form [Scale] {m : AsymptoticVector3 → AsymptoticVector3} (hm : Regular m)
      {r R : 𝓡} (hr : 0 < r) (hR : 0 < R)
      {o : AsymptoticVector3} (hs : ∀ y, m y ≠ 0 → ‖y - o‖ < ‖r‖)
      {d} (j : Col (VJet d)) :
    cform j (cout d r R (fun x => NearlyInternal.cLeray m (o + x))) =
      R⁻¹ ^ 3 * spaceIntegral (fun y => dotProduct (ceval j (R⁻¹ • (y - o))) (m y))

namespace VJet

export HarmMomentTheory (exists_norm_cform cin_form cout_form)

variable [Scale]

theorem norm_le_of_cform [HarmMomentTheory] {d} {q : Col (VJet d)} {r : ℝ}
    (h : ∀ p, ‖cform (fixed p) q‖ ≤ r) : ‖q‖ ≤ r := by
  obtain ⟨p, hp⟩ := exists_norm_cform q
  exact hp ▸ h p

end VJet

end SolidHarmonic

end

end OAI.Analysis.Harmonic
