module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideGarter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Encore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFinale

/-!
# Glider poses, each packet alone

Checking the pose conditions even in shifting axial gauges.
Target some extra information:
* movements, for later rate tests including against another layer;
* arc of the labels **modulo axial shifts**.
(Individual labels needn't vary well at all!)
Cf. `Garter` for reference motion in quiet water.

Includes startup compatibility on quiet probes (`Take.Heat`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

variable [Spindle]
open Spark

section
variable [Zoom]

def Notches (a : Take) (z : DSL.Coord K) (c : K) :=
  spindleGuard a 45 (height a z) c

/-- On a probe: pose readiness and control through stamped lifts. -/
def Swayed (a : Take) (t : Toll) (c : Costume K) (x : K → K4)
    (r z : K → K) : Prop :=
  ∃ σ, Charged t.wide false c x σ ∧ Lined c x σ ∧
    ∀ e b, Place c.gear c.short (c.half e) x (σ e) b →
      Firm t (c.half e) b ∧
      Moves (3*t.cap) (fun u => (c.shot e u).g (x u)) ∧
      Arc (fun u => (b u).1 - offset (r u) (z u) e) ∧
      ∃ p, ∀ u ∈ delta, Notches a (b u) p

end

class Waketide : Prop where
  wake [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p →
      ∀ ⦃a : Take⦄ ⦃t⦄, a.role = .fly → a.At s t → ∀ v x, openWake a.b t v x →
        Swayed a t ((a.booth t).pull v) x (fun u => v u 0) (fun u => v u 1)
  quiet [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → warm s →
      ∀ ⦃a : Take⦄ ⦃t⦄, a.role = .fly → a.At s t → ∀ v x, openQuiet a.b v x →
        Swayed a t ((a.costume t).pull v) x 0 0
  heat [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → warm s →
      ∀ ⦃a : Take⦄ ⦃t⦄, a.role = .fly → a.At s t → a.Heat t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
