module

public import OAI.Analysis.Fourier.RealSobolev.Isometry
import OAI.Analysis.Fourier.WeightedSobolev.LebesgueEmbedding

/-!
# Uniform distance on a Sobolev space

In three space dimensions and with Sobolev order at least two, the
essential uniform distance of two real fields is the uniform norm of
the difference of their continuous representatives.
-/

namespace OAI.Analysis.Fourier.RealSobolev

@[expose] public noncomputable section

open _root_.MeasureTheory WeightedSobolev VectorCalculus

/-- Essential uniform distance of physical representatives. On the
Sobolev range embedding into L∞, this is finite and independent of
representatives. -/
def uniformDistance (d m : ℕ) {k : ℕ} (f g : Space d m k) : ℝ :=
  (eLpNorm (fun x => f.1 x - g.1 x) ⊤ volume).toReal

variable {m k : ℕ}

theorem uniformDistance_isometry (hk : 2 ≤ k) (f g : Sobolev k (V m)) :
    uniformDistance 3 m (physicalIsometry k m f) (physicalIsometry k m g) =
      ‖f.toBoundedContinuous - g.toBoundedContinuous‖ := by
  have hw : 2 ≤ (Weight.polynomial k).order := hk
  rw [← map_sub, ← HartleySpace.norm_toLp_top hw, map_sub, Lp.norm_def]
  have agree (a : Sobolev k (V m)) : (physicalIsometry k m a).1 =ᵐ[volume] a.toLp ⊤ :=
    (physicalIsometry_ae a).trans (HartleySpace.toLp_ae hw le_top a).symm
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae
    (((agree f).sub (agree g)).trans (Lp.coeFn_sub (f.toLp ⊤) (g.toLp ⊤)).symm))

end

end OAI.Analysis.Fourier.RealSobolev
