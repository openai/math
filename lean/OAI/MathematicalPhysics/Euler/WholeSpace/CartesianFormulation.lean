module

public import OAI.MathematicalPhysics.Euler.WholeSpace.Evolution
public import OAI.Analysis.Sobolev.OrderedDerivativeNorm
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Statement
import OAI.MeasureTheory.Integral.IntegralLpNorm
import OAI.Analysis.VectorCalculus.Intrinsic
import OAI.Analysis.VectorCalculus.CurlAndSymmetry

/-!
# Cartesian and intrinsic formulations of forced Euler flow

The ordered H^k norm, uniform energy, and pointwise support conditions
agree with their counterparts in the harmonic-transfer construction.
-/

namespace OAI.MathematicalPhysics.Euler.WholeSpace

public section

open NavierStokes Analysis.VectorCalculus Analysis.Sobolev Set
open _root_.MeasureTheory OAI.MeasureTheory.Integral

variable {I : Set ℝ} {u f : ℝ → Space → Space} {p : ℝ → Space → ℝ}

theorem of_smoothFlow (h : HarmonicTransfer.SmoothFlow u p f I) :
    IsForcedFlowOn I u p f where
  velocity := h.u_smooth
  pressure := h.p_smooth
  force := h.f_smooth
  divergence t ht x := by
    rw [← coordDivergence_eq_trace]
    exact h.div _ ht x
  momentum t ht x := by
    rw [← advect_eq_fderiv, ← grad_eq_gradient]
    exact h.momentum _ ht x

theorem energy_of_finiteEnergy (h : HarmonicTransfer.FiniteEnergy u I) :
    HasBoundedEnergyOn I u := by
  obtain ⟨C, h⟩ := h
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
  exact iSup₂_le fun t ht => by simpa [integralLpNorm_finite (p := 2) (by simp) (by simp)] using h t ht

theorem support_of_supported {S : ℝ → Set Space} (h : HarmonicTransfer.Supported u f I S) :
    VorticityAndForceSupportedOn I S u f :=
  fun t ht x hx =>
    ⟨curl_eq_zero_iff_isSymmetric.mp (h t ht x hx).2, (h t ht x hx).1⟩

theorem hNorm_eq (k : ℕ) (f : Space → Space) :
    HarmonicTransfer.hNorm k f = orderedL2Norm k f := by
  unfold HarmonicTransfer.hNorm orderedL2Norm
  simp [integralLpNorm_finite (p := 2) (by simp) (by simp)]

end

end OAI.MathematicalPhysics.Euler.WholeSpace
