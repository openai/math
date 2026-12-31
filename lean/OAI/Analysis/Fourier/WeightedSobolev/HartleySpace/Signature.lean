module

public import OAI.Analysis.Fourier.WeightedSobolev.Definition
public import OAI.Analysis.VectorCalculus.DistributionalDivergence
public import Mathlib.Analysis.Fourier.LpSpace


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

public section
namespace OAI.Analysis.Fourier.WeightedSobolev.HartleySpace

open _root_.MeasureTheory FourierTransform
open scoped RealInnerProductSpace
open scoped NormEstimates.FastNormed VectorCalculus.FastVector HeatKernel.FastLp FastSob

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

/-- The Sobolev space is identified via `toLp` with a weighted Fourier space
as follows. Here `complexify` is intended as an inclusion into L²
of fields valued in a complex Hilbert space, to take the Fourier transform. -/
structure FourierDescription (w : Weight) (complexify : SpatialL2 E → SpatialL2 F) : Prop where
  ae (f : HartleySpace w E) : (f.toL2 : R3 → E) =ᵐ[volume] f
  injective : Function.Injective (toL2 (w := w) (E := E))
  range (u : SpatialL2 E) :
    (∃ f : HartleySpace w E, f.toL2 = u) ↔ MemLp (fun ξ => w ξ • 𝓕 (complexify u) ξ) 2 volume
  norm (f : HartleySpace w E) :
    ‖f‖ₑ = eLpNorm (fun ξ => w ξ • 𝓕 (complexify f.toL2) ξ) 2 volume

structure VelocityDescription : Prop where
  space (w) : FourierDescription w ((VectorCalculus.ofRealVec (d := 3) ℂ).compLpL 2 volume)
  representative (w) (f : HartleySpace w R3) : 2 ≤ w.order → ∀ x, f.toBoundedContinuous x = f x
  projector (w) (f : HartleySpace w R3) :
    VectorCalculus.Solenoidal (leray f : R3 → R3) ∧
      ∀ g : HartleySpace w R3, VectorCalculus.Solenoidal (g : R3 → R3) → ⟪leray f, g⟫ = ⟪f, g⟫
  gaussian (w) (f : HartleySpace w R3) (t : ℝ) : 0 ≤ t → (HartleySpace.heat t f : R3 → R3) = HeatKernel.heat t f
  response (w) (f g : HartleySpace w R3) (t : ℝ) : 2 ≤ w.order → 0 < t →
    ∃ h : HartleySpace w R3,
      (h : R3 → R3) = VectorCalculus.matrixDivergence (HeatKernel.heat t (fun x => VectorCalculus.outer (f x) (g x))) ∧
      HartleySpace.stokes t (HartleySpace.outer f g) = leray h

end OAI.Analysis.Fourier.WeightedSobolev.HartleySpace
