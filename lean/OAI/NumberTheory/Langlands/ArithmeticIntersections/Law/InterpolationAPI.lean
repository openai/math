module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HasHeightLaw.HeightLaw
public import OAI.NumberTheory.Langlands.Profile.Zoom

/-!
# Analytic completion of the height law: interface

Geometric input: height with affine law on Jordan profiles,
symmetries and restriction for the corresponding intercept.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Law

open Set Filter _root_.MeasureTheory Function TimeGroup
open scoped NNReal ENNReal Topology

universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Geometric input for affine relaxation and symmetries. `J` is only used on Jordan profiles. -/
structure Source (h : ℝ → Profile G → ℝ≥0∞) (J : Profile G → ℝ≥0∞) : Prop where
  input (w) : ∃ c p, RecoveryInput w (h w) c p
  affine {f : Profile G} : f.Jordan → ∀ w, f.mass < w →
    h w f = ENNReal.ofReal ((w - f.mass) * f.moment) + J f
  smul {f : Profile G} : f.Jordan → ∀ a : ℝ≥0, J (a • f) = (a : ℝ≥0∞)^2 * J f
  zoom {f : Profile G} : f.Jordan → ∀ z, J (f.zoom z) = ENNReal.ofReal ((scale z)⁻¹) * J f
  dual {f : Profile G} : f.Jordan → J f.dual = J f

def Bound (J : Profile G → ℝ≥0∞) (k : Profile G) (d e : ℝ) : Prop :=
  ∀ f g : Profile G, f.Jordan → g.Jordan → J f ≠ ∞ → J g ≠ ∞ →
    (∫⁻ z, J (f + g.zoom z⁻¹) * ENNReal.ofReal (k z) ∂kappa G) ≤
      ENNReal.ofReal e * J f + ENNReal.ofReal d * J g

/-- Sharp restriction at widths where the positive-codimension hypothesis
is ensured by the intercept formula alone. -/
def Restriction (J : Profile G → ℝ≥0∞) : Prop :=
  ∀ k : Profile G, k.Jordan → ∀ a b : ℝ, 0 < a → 0 < b → J k < ENNReal.ofReal (a * b) →
    Bound J k (k.moment + a) (k.mass + b)

class Theory : Prop where
  heightLaw {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {h : ℝ → Profile G → ℝ≥0∞} {J : Profile G → ℝ≥0∞}
    (hs : Source h J) (hr : Restriction J) :
    ∃ E, HasHeightLaw h E ∧ ∀ f : Profile G, f.Jordan → E f.signal = J f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Law
