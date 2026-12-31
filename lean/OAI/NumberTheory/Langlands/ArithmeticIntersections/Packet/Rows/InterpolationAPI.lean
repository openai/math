module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailBasic

/-!
# Row height proof interfaces

Final energy restriction calculation of stabilization (§ on restriction and
convolution).
For a table of intersection costs we combine a pointwise upper bound
(`Bound`, see `Rise`) with a Darboux lower estimate
(`Pays`, see `Pay`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Rows

/-- Heights of the intersection of the two-row sum U with a triangle;
arguments i d e for active epoch and widths. The two profiles are implicit. -/
abbrev Table (G : Type) [TopologicalSpace G] [MeasurableSpace G] :=
  ℝ → ℝ → ℝ → Profile G → ℝ≥0∞

variable (N : Profile G → ℝ → ℝ → ℝ) (f g : Profile G)

/-- Price control. -/
def Bound (t : Table G) : Prop :=
  intercept N f ≠ ∞ → intercept N g ≠ ∞ →
  ∀ i : ℝ, ∀ ⦃k : Profile G⦄ ⦃d e x y : ℝ⦄, Wide N k x y →
    x ≤ d - f.mass → y ≤ e - g.mass →
      t i d e k ≤ ENNReal.ofReal
        ((f.moment + g.moment) * N k (d - f.mass) (e - g.mass) +
          y * (intercept N f).toReal + x * (intercept N g).toReal)

def bill (d e : ℝ) (z : TimeGroup G) : ℝ≥0∞ :=
  intercept N (f + g.zoom z⁻¹) + ENNReal.ofReal
    ((f.moment + g.moment) * ((d - f.mass) + scale z * (e - g.mass)))

/-- Thin-band lower estimate. -/
def Pays (t : Table G) : Prop :=
  ∀ i : ℝ, ∀ ⦃d e⦄, f.mass < d → g.mass < e →
    ∀ ⦃k : Profile G⦄, k.Jordan → ∀ b : ℝ,
      ENNReal.ofReal b <
        ∫⁻ z, bill N f g d e z * ENNReal.ofReal (k z) ∂kappa G →
      ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, ENNReal.ofReal (b*r) ≤ t i d e (r • k)

end Rows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
