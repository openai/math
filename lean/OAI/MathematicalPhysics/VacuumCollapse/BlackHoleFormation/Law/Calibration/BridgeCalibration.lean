module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.LawExactSegment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration.BridgeMid

/-!
# Calibration on a segment past contact

The contact address calibrates thresholds for chamber transmission
via a compact portion of Cauchy horizon. We use the *same* address for
clock pricing at contact, and for signal burial everywhere on the open
hidden segment.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration

set_option autoImplicit false

open SmoothBranching
open Set Filter Physical

def Hidden (t : Team) (y : V 3) (δ M h d : ℝ) : Prop :=
  let c := t.sample y h
  Rate c.scene t.a.c c.s.seat.panel (t.line y).z δ M d (c.scene.D \ c.scene.R)

structure Segment (t : Team) (y : V 3) : Prop where
  hidden : ∀ h ∈ Ioo 0 (t.width y), ∃ δ > 0, ∃ M > 0, ∃ d, Hidden t y δ M h d
  peak : ∃ δ > 0, ∃ M > 0, ∀ᶠ d in atTop, Hidden t y δ M (Real.exp (-d)) d
  stop : ∃ δ > 0, ∃ M > 0,
    let c := t.sample y 0
    ∀ n u, 0 ≤ c.depth n u →
      Rate c.scene t.a.c c.s.seat.panel (t.line y).z δ M (c.depth n u) {c.deck.e (u, n)}

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration
