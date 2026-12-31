module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Note
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Strings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CrystalMusic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Peak

/-!
# Transport solvability for aperture fields

See ADS `roptic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

namespace Wave
variable [Zoom] (a : Wave)

/-- Authority to force in a beat patch. -/
structure Drive (f patch : Note) : Prop where
  band : a.Band a.core f
  paid : Paid (a.w 160) (slab a.core) f
  eq {x y} : a.beat.Pair x y → f x = f y
  patch_paid : Paid (a.w 160) (slab a.core) patch
  patch_eq {x y} : a.beat.Pair x y → patch x = patch y
  range : ∀ x ∈ slab a.core, patch x ∈ Icc 0 1
  hit : ∀ x ∈ slab a.core, ∃ s ∈ Icc 0 a.travel, 0.5 ≤ patch (f.orbit s x)

/-- Linear solves needed for the campaign. -/
structure Plays : Prop where
  chord : Strings a.chord (a.w 50) a.mute none
  beat {f patch} : a.Drive f patch →
    Strings a.beat (a.w 185) f (some {x | patch x ≠ 0})
  chime : Crystal.Choir a.p a.peak → ∀ m : a.Move, m.Correct →
    Strings m.schedule (a.w 50) a.tune none

end Wave

class CrystalTheory : Prop where
  plays [Zoom] (a : Wave) : a.Valid → a.Plays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
