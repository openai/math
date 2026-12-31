module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.CloseNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.QuietProps

/-!
# Tracing a successful render

Conditions from closing the cylinder solve, for continuing the actual
solution on the slabs (Ri). We work at the anchor value of the family
parameter; there is no need to feed *each* parameter into a successful
disk weld. In particular a single high-probability trace theorem will
suffice. The ticket argument selecting disk offsets can test the sizes
of traces of remainder fields depending internally on the noise.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stat Stat.D Render

open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [Freq]
local notation "N" => Freq.N

/-- Equations and size of remainders in the metric and stress. -/
structure Holds (d : Hy Core) (δ : ℝ) (X u c h : Hy Tensor) : Prop where
  metric : Ev (h = d.g + u + X)
  stress : Ev (grav h = d.stress + c + impost d X)
  val (k : ℕ) : 1 ≤ k → u ≲g[subpow, metricG N k] radius N (δ/2)
  stressCost (k : ℕ) : 1 ≤ k → c ≲g[subpow, plusG N k] radius N (δ/2)
  peak (k : ℕ) : u ≲g[subpow, scC N k] radius N (δ/2)

/-- The actual rendered cylinder falls into a fixed program with
high probability, for some value of its parameters depending on
the realized noise. -/
def Anchored (d : Hy Core) (ag δ : ℝ) (M : Family (Master NoiseSlot))
    (h : Family (Dice → Tensor)) : Prop :=
  ∃ (T : Hy Type) (_ : ∀ [UIdx], Nonempty T) (U : Family (T → Parts))
    (u c : Family (Dice → Tensor)),
    Batch d δ U ∧ ∀ᶠ (ω : Family Dice) in odds, ∃ t : Family T,
      Readout ag δ M d (U t) ω ∧
      Holds d δ ((M d (U t)).X N ω) (u ω) (c ω) (h ω)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri
