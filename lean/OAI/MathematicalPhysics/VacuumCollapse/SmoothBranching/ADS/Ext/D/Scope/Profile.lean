module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeWide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideTide

/-!
# A profile to control movements

Here we give actual geometry clients (checking the containment
criteria of the compact solver in the annulus) an abstract description
of footprints. The zones have trap criteria involving:

* a threshold, respecting the lip gap;
* sometimes an upper depth test;
* sometimes omission of an aperture.

`Profile` is used for the full wing choices on a ticket. Which of
the three regimes applies depends on the layer: D short chord,
A long chord, or occupations farther in. See `Fences` for
the resulting full-ticket traps, `Tube` and `Long` for additional
ones for individual wings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Zoom]

/-- Above a given depth, through twice H width, omitting an aperture. -/
abbrev belt (a : Ann K) (d : Dial K) (b j : K) :=
  shady a d b (2 * d.Hdiam) j

/-- Depth test: lip gap respected. -/
structure Threshold (d : Dial K) (b : K) : Prop where
  pos : 0 < b
  cap : b ≤ 0.1 * d.Hdiam
  lip : b ≤ 1e-8 * d.a ∨ 30 * d.a ≤ b

/-- Wing licensed at a given layer of a full survey. -/
structure Profile (a : Ann K) (d : Dial K) (i : Year.Cell) (w : Wing K) : Prop where
  short : i.rank.val < 3 → ∃ f, Geo.Tide a d f (Geo.row i) false w
  long : i.rank = 4 → Relay.Fly.Tide a d w
  far : 3 ≤ i.rank.val → i.rank ≠ 4 →
    ∀ {x}, Geo.Lamp w x →
      0.18 * d.Hdiam ≤ a.level x ∧
      (Fuzzy (a.level x) (2 * d.Hdiam) → d.Admit a 594 x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope
