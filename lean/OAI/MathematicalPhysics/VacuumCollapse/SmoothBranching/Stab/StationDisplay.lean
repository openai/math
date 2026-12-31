module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationConsole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationVenue

/-!
# Full station display

Remaining observation fields, including those depending on a `Turf`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false

class Display [Bench] where
  cut : Station → ℝ
  slots : Station → (θ : Turf) → ℝ → Cusp.Slots θ
  cmd : Station → Cmd

variable [Bench] [Scope] [Venue] [Display]

/-- Observe a station; used on the actual turf only. -/
abbrev view (s : Station) (θ : Turf) : Console θ where
  P := Scope.P s
  scene := Scope.scene s
  damp := Scope.damp s
  k := Scope.k s
  rates := Scope.rates s
  tape := Scope.tape s
  u := Scope.u s
  cap := Scope.cap s
  east := Scope.east s
  xi := Scope.xi s
  v := Scope.v s
  site := Venue.site s
  cut := Display.cut s
  cmd := Display.cmd s
  slots := Display.slots s θ

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
