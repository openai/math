module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineAuroraJar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Criteria to localize movements

We want simple criteria for closing off an analysis in smaller
regions (for contraction, for recovery) and closing off a list
of labels at a given point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open ZoomCalc
variable [Request] [Design] [Forecast] [Zoom]

namespace Place.Book
variable (b : Book)

/-- Allowed dependence: small pocket motions, not essentially
decreasing depth. -/
def Step (X Y : KV 4) : Prop :=
  ∃ p q, b.Shutter p ∧ b.Shutter q ∧ b.ann.pocketChart p = X ∧ b.ann.pocketChart q = Y ∧
    Price (0.8*b.d) (q - p) ∧ Fuzzy (p 2) (q 2)

def PocketWide (U : Set (KV 4)) : Prop :=
  ∀ ⦃p q⦄, b.Shutter p → b.Shutter q → b.ann.pocketChart p ∈ U →
    Price (0.8*b.d) (q - p) → High (2*b.d) (q 2 - p 2) → b.ann.pocketChart q ∈ U

end Place.Book

namespace Engine.Aurora

open Place G.Head

def Thin {m : Menu} (g : Score m K) : Prop :=
  ∀ h, ∃ p q, ∀ r, r ≠ p → r ≠ q →
    (g.hard h).knot r = 0 ∧ (g.hard h).tick r = 0

variable {b : Book} {j : Jar b}

/-- Further label restrictions resulting from masking. -/
structure Show.Paid (s : Show j) (d : SeatPoint) (l : Ticket b.page) : Prop
    extends s.Admits d l where
  thin : Thin l.2
  range : l.1 = 0 → j.g.Range b.f l.2
  fee ⦃c job⦄ ⦃r : Ray b.page⦄ ⦃x⦄ :
    s.Entry d c job l.1 (r.put x) → j.g.Range b.f (l.2 - Slate.copy (r.put x))

end Engine.Aurora

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
