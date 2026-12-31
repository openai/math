module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Rudder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroCompass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger

/-!
# Current reading

Reflecting proof. The angular field at the primary cell (ADS
chapter I), with corrections. Contract relating the chosen current
in real normalizations to the phase-averaged momentum velocity at
the regular station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

open Ultra ZoomCalc Wave

variable [Request] [Design] [Book] [Block] [Loom] [Loft] [Vapor] [Cleared] [Rudder]

class NeedleRead : Prop where
  eq : ∀ n : Hy (V 3), Ev (rad n = 1) → ∀ k : KS2, Reads k.val n →
    Reads (breeze Cleared.x.boat k) ((book.factor * target) • Rudder.now.vec n)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
