module
public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Currency
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A bound on mean cost

For threshold in `(X-D, X)`, averaged cost is at most rank times
a uniform factor `K` and a budget `F`. We use the positive part,
integrated as an extended nonnegative function; finiteness also
gives rationality of a.e. cut there.
-/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal
namespace OAI.NumberTheory.BSD.C07

variable {A : AC}

/-- Cost bound in the mean over `(X-D,X)`. -/
structure MeanBound (B : A.Bundle) (z : ℝ → B.DCut) (X D K F : ℝ) : Prop where
  pos : 0 < D
  nonneg : 0 ≤ B.rank * K * F
  measurable :
    AEMeasurable (fun t => (B.cost (z t)).toENNReal) (volume.restrict (Ioo (X-D) X))
  lintegral_le :
    (∫⁻ t in Ioo (X-D) X, (B.cost (z t)).toENNReal) ≤
      ENNReal.ofReal (D * B.rank * K * F)

namespace MeanBound

variable {B : A.Bundle} {z : ℝ → B.DCut} {X D K F : ℝ}
variable (h : MeanBound B z X D K F)
include h

lemma finite : (∫⁻ t in Ioo (X-D) X, (B.cost (z t)).toENNReal) < ∞ :=
  h.lintegral_le.trans_lt ENNReal.ofReal_lt_top

lemma ae_dgood :
    ∀ᵐ t ∂(volume.restrict (Ioo (X-D) X)), B.DGood (z t) := by
  filter_upwards [ae_lt_top' h.measurable h.finite.ne] with t ht
  exact (B.cost_ne_top _).mp (WithTop.toENNReal_lt_top.mp ht).ne

lemma exists_good {R : ℝ → Prop} (hR : ∀ᵐ t ∂(volume.restrict (Ioo (X-D) X)), R t) :
    ∃ t ∈ Ioo (X-D) X, R t ∧ B.cost (z t) ≤ (B.rank * K * F : ℝ) := by
  by_contra hc
  have hint :
      (∫⁻ _t in Ioo (X-D) X, ENNReal.ofReal (B.rank * K * F)) =
        ENNReal.ofReal (D * B.rank * K * F) := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_sub_cancel, mul_comm,
      ← ENNReal.ofReal_mul h.pos.le]
    simp only [mul_assoc]
  have hμ : volume.restrict (Ioo (X-D) X) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_sub_cancel]
    exact (ENNReal.ofReal_pos.mpr h.pos).ne'
  apply (h.lintegral_le.trans_eq hint.symm).not_gt
  apply lintegral_strict_mono hμ h.measurable (hint.trans_ne ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hR] with t ht hr
  exact lt_of_not_ge fun hh => hc ⟨t, ht, hr,
    (WithTop.toENNReal_le_ofReal h.nonneg).mp hh⟩

lemma relax {K' F' : ℝ} (hle : B.rank * K * F ≤ B.rank * K' * F') :
    MeanBound B z X D K' F' where
  pos := h.pos
  nonneg := h.nonneg.trans hle
  measurable := h.measurable
  lintegral_le := by
    apply h.lintegral_le.trans (ENNReal.ofReal_le_ofReal _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hle h.pos.le

lemma congr {B' : A.Bundle} {z' : ℝ → B'.DCut}
    (hr : B.rank = B'.rank)
    (he : ∀ᵐ t ∂(volume.restrict (Ioo (X-D) X)), B.cost (z t) = B'.cost (z' t)) :
    MeanBound B' z' X D K F := by
  have hfun : (fun t => (B.cost (z t)).toENNReal) =ᵐ[volume.restrict (Ioo (X-D) X)]
      (fun t => (B'.cost (z' t)).toENNReal) :=
    he.mono fun _ ht => congrArg _ ht
  refine ⟨h.pos, hr ▸ h.nonneg, h.measurable.congr hfun, ?_⟩
  rw [← hr, ← lintegral_congr_ae hfun]
  exact h.lintegral_le

end MeanBound
end OAI.NumberTheory.BSD.C07
