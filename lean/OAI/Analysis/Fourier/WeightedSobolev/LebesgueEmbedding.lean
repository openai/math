module

public import OAI.Analysis.Fourier.WeightedSobolev.Density
import OAI.MeasureTheory.Integral.IntegralLpNorm

/-!
# Embedding a weighted Sobolev space into Lebesgue spaces

In three dimensions a weight of order at least two gives a bounded
continuous representative. Interpolation with its square-integrable
representative gives a continuous embedding at every exponent from two
to infinity. At infinity the norm is the supremum of the continuous
representative.
-/

open MeasureTheory Filter OAI.MeasureTheory.Integral
open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier.WeightedSobolev.HartleySpace

public section

open scoped ENNReal FastSob FastLp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Weight}

theorem eLpNorm_le_of_two_top {q : ℝ≥0∞} (hq : 2 ≤ q) (u : HartleySpace w E) {B : ℝ}
    (h2 : ‖u.toL2‖ ≤ B) (ht : eLpNorm u ⊤ volume ≤ ENNReal.ofReal B) :
    eLpNorm u q volume ≤ ENNReal.ofReal B := by
  have hm := (HartleySpace.memLp u).aestronglyMeasurable
  rw [← integralLpNorm_eq hm] at ht ⊢
  refine integralLpNorm_interpolate (by norm_num) hq ?_ ht
  rw [integralLpNorm_eq hm, ← eLpNorm_congr_ae
    (HartleySpace.toL2_ae u), ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h2

variable [FiniteDimensional ℝ E]

theorem toLp_ae (hw : 2 ≤ w.order) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    ∀ u : HartleySpace w E, u.toLp p =ᵐ[volume] u := by
  let J := ContinuousLinearMap.prod
    (HartleySpace.toL2 (w := w) (E := E)) HartleySpace.toBoundedContinuous
  have hb (u : HartleySpace w E) : eLpNorm u p volume ≤ ENNReal.ofReal ‖J u‖ := by
    apply eLpNorm_le_of_two_top hp u (le_max_left _ _)
    rw [eLpNorm_exponent_top (HartleySpace.memLp u).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x =>
      (HartleySpace.norm_apply_le hw u x).trans (le_max_right _ _))
  have hm (u : HartleySpace w E) : MemLp u p volume :=
    (hb u).trans_lt ENNReal.ofReal_lt_top
  let H : HartleySpace w E →ₗ[ℝ] Leb p E :=
    { toFun := fun u => (hm u).toLp _
      map_add' u v := ((hm _).toLp_congr _
        (Eventually.of_forall (HartleySpace.add_apply hw u v))).trans ((hm u).toLp_add (hm v))
      map_smul' c u := ((hm _).toLp_congr _
        (Eventually.of_forall (HartleySpace.smul_apply hw c u))).trans ((hm u).toLp_const_smul c) }
  have hH (u) : ‖H u‖ ≤ ‖J‖ * ‖u‖ := by
    change ‖(hm u).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    refine le_trans ?_ (J.le_opNorm u)
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb u)
  exact HartleySpace.realizeFrom (HartleySpace.toLp p) rfl
    (H.mkContinuous _ hH) fun u => (hm u).coeFn_toLp

theorem norm_toLp_top (hw : 2 ≤ w.order) (u : HartleySpace w E) :
    ‖u.toLp ⊤‖ = ‖u.toBoundedContinuous‖ :=
  (norm_eq_lpTop ((toLp_ae hw le_top u).trans
    (.of_forall fun x => (HartleySpace.toBoundedContinuous_apply hw u x).symm))).symm

end

end OAI.Analysis.Fourier.WeightedSobolev.HartleySpace
