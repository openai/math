module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shaft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra

/-!
# Gliders between the poles

Checking the layer against the only other layer to share its region.
For glider vs rim there'll be strong clearance, and we have a simple
condition for stamped rate tests. (Glider vs glider, by contrast, will
use *weak* clearance.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

open Spark

class Blend : Prop where
  years [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.fly.Years
  mixed [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.fly.Mixed .rim
  /-- For quiet probes: through encounters with these movement
  conditions we also have the pairing rate tests. -/
  sync [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill}
      {a b : Take} {t} :
    p.OK → s.OK p → a.role = .fly → b.role = .rim →
    a.At s t → b.At s t → a.crop = b.crop → a.short = b.short →
    ∀ v e i (z y : Label),
      let f := a.half e ∘ v
      let g := b.half i ∘ v
      (∀ u ∈ delta, (f u).win.pos (z u) = (g u).win.pos (y u)) →
      Moves (3*t.cap) (fun u => pointers (f u).shot (z u)) →
      Moves (3*t.cap) (fun u => (f u).shot.g ((f u).win.pos (z u))) →
      (Lit g y → Moves (100*t.cap) (fun u => (g u).shot.dir (y u))) →
        Sync t.wide .clear a.short e f g z y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
