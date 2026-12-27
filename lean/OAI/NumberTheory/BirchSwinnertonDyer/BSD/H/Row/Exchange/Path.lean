module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Continuous

/-!
# Binary-stack profiles and the template for the hyperbola comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange

open Real MeasureTheory Filter Set
open scoped Topology

/-- Shape properties of the normalized binary stack weight with variable base scale. -/
structure Profile (f : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ univ f
  mono : Monotone f
  excess : Antitone fun c => f c - c
  clipped : ∀ {c}, c ≤ 0 → f c = f 0
  bound : ∀ c, c ≤ f c

theorem Profile.continuous {f} (hf : Profile f) : Continuous f :=
  continuousOn_univ.mp (hf.convex.continuousOn isOpen_univ)

structure Law (f : ℝ → ℝ) (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  nonneg : ∀ᵐ w ∂μ, 0 ≤ w
  mean : Integrable (fun w => w) μ
  price : ∀ c, f c = ∫ w, max w c ∂μ

/-- A slice of the product stack weight and its calibration along `u*v=c`. -/
structure Slice (f g : ℝ → ℝ) (c : ℝ) (H : ℝ → ℝ → ℝ) : Prop where
  convex_u : ∀ v, ConvexOn ℝ univ (H · v)
  convex_v : ∀ u, ConvexOn ℝ univ (H u)
  submod : ∀ {u u' v v'}, u ≤ u' → v ≤ v' →
    H u' v' + H u v ≤ H u' v + H u v'
  factor : ∀ {u v}, 0 < u → 0 < v → u * v = c → H u v = f v * g u
  partials : ∀ {u v a b}, 0 < u → 0 < v → u * v = c →
    HasDerivAt f a v → HasDerivAt g b u →
    HasDerivAt (H · v) ((f v - v*a) * b) u ∧
    HasDerivAt (H u) ((g u - u*b) * a) v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Exchange
