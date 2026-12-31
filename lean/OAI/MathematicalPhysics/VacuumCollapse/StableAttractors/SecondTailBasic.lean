module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

/-!
# Wedge-smooth and tail bounds

The remainder-based version of [V] H2. Use with
well-behaved drums (`Drum.Sound`, [V] H1), time interval open. Fields in
aligned coordinates (source at `D.o`). `WSmooth`, `PureTail` are insensitive
to **all values on the axis**: there we only test the regular part. Thus,
for example, we can estimate a wave equation residual from its values
off-axis without promising anything yet about its regularity on-axis.

Off-axis require ambient smoothness through boundaries (for families,
each finite order separately). No norm on a thickening needed: we only
test at points in the wedge (also the cove, for the regular part).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Wedge.Drum

/-- Where the tail part may be needed. -/
def strip (D : Drum) : Set (X 4) := D.band D.tail

/-- Costs for aligned derivatives, on the punctured strip. -/
def cost (D : Drum) (p : X 4) : Fin 4 → ℝ :=
  X.cons 1 (fun i => (D.ρ p) ^ (-wt D.b i))

end Wedge.Drum

namespace Tail
open Wedge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth throughout the cove (small rectangle around axis), with
unit-cost symbol estimates scaled by a size envelope `w`. -/
def Regular (G : Gauge) (D : ℋ Drum) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ))
    (a : ℋ (X 4 → E)) : Prop :=
  ∀ p : ℋ (X 4), Ev (p 0 ∈ I ∧ p ∈ D.cove D.tail) →
    G.Sym ⊤ a p 1 (w (p 0))

/-- A pure order-`b` tail near the axis: off-axis within the wedge in
the cove, supported between the lower and upper barriers, with symbol
estimates as for size `w · ρᵇ`. Include vanishing at lower boundary. -/
structure PureTail (G : Gauge) (D : ℋ Drum) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ)) (b : ℝ)
    (f : ℋ (X 4 → E)) : Prop where
  below : Ev (∀ p : X 4, p 0 ∈ I → p ∈ D.cove D.tail → p ∈ D.punct →
    D.v p ≤ D.lo (D.θ p) → f p = 0)
  local_uc : ∀ p : ℋ (X 4), Ev (p 0 ∈ I ∧ p ∈ D.cove D.tail ∧ p ∈ D.punct ∧ D.v p ≤ D.hi (D.θ p)) →
    UCAt ⊤ f p
  band : ∀ p : ℋ (X 4), Ev (p 0 ∈ I ∧ p ∈ D.strip ∧ p ∈ D.punct) →
    G.Sym ⊤ f p (D.cost p) (w (p 0) * (D.ρ p) ^ b)

/-- Decomposition of a field near the tip, given the regular part. -/
structure CoveSplit (G : Gauge) (D : ℋ Drum) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ)) (b : ℝ)
    (f a : ℋ (X 4 → E)) : Prop where
  regular : Regular G D I w a
  pure : PureTail G D I w b (f - a)

/-- Wedge-smooth: unit-cost estimates outside strip, and at the tip
a splitting into a regular part and a pure tail of order `b`. -/
structure WSmooth (G : Gauge) (D : ℋ Drum) (I : ℋ (Set ℝ)) (w : ℋ (ℝ → ℝ)) (b : ℝ)
    (f : ℋ (X 4 → E)) : Prop where
  split : ∃ a : ℋ (X 4 → E), CoveSplit G D I w b f a
  outside : ∀ p : ℋ (X 4), Ev (p 0 ∈ I ∧ p ∈ D.wedge ∧ p ∉ D.strip) →
    G.Sym ⊤ f p 1 (w (p 0))

/-- Classical version of `CoveSplit`. Though phrased via tests on
sequences, for these fixed fields this gives *uniform* bounds and
`COn` top in the ordinary sense, on the indicated regions. -/
def ClassicalPart (D : Drum) (I : Set ℝ) (w : ℝ → ℝ) (b : ℝ)
    (f a : X 4 → E) : Prop :=
  CoveSplit ordinary D I w b f a

/-- Classical version of `WSmooth`: in particular the regular
part can be chosen classical too. -/
structure ClassicalWSmooth (D : Drum) (I : Set ℝ) (w : ℝ → ℝ) (b : ℝ)
    (f : X 4 → E) : Prop where
  split : ∃ a : X 4 → E, ClassicalPart D I w b f a
  smooth : WSmooth ordinary D I w b f

end Tail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
