module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.CollierHours
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen

/-!
# Hollow-tag annihilation

The vanishing tests on a star cohort (F.D7, used in D9–10). For
retained transactions this means no spill on a fresh row in the
transaction with one leg missing, and no spill on the host row
in the full transaction. For wall transactions we need stronger
tests on the actual retained mixed coefficient. These tests concern
the metric and stress rows; we *want* the optical effect, not its
annihilation!
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

section
namespace Kiln

noncomputable section
open ZoomCalc Ultra
open Place Aurora
variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

open Finset

structure Coal (o : Office b) : Prop where
  wage {j} {d : Date b.page} {u} {F : Batch o.a} :
    0 < j → j ≤ d.val → Captain o (.wage j true) u →
    F.Good o.toJar (.wage j true) → F.Night d → (∃ q, Price q F) → F.Hollow d →
    (∀ h, due o (.fresh j) (jet o.rig u (F.HP o u j) (univ.erase h)) = 0) ∧
      due o (.host j) (jet o.rig u (F.HP o u j) univ) = 0
  dew {e : Age} {F : Batch o.a} {d} : e.Valid b → e.stage = .cut →
    F.Good o.toJar e → F.Night d → (∃ q, Price q F) → F.Hollow d →
    ∀ {I : Finset Part}, 2 ≤ I.card →
      let z := (F.moonPack o 0).grit o.rig I
      ∀ p {l : Label b.page}, CartInt l → (l.1 = 0 ∨ (I ≠ univ ∧ l.1.Single)) →
        Packet.seats z.y p l = 0 ∧ Packet.seats z.F p l = 0

end
end Kiln
end

open ZoomCalc Place

class HourTheory [Request] [Design] [Forecast] [Size] [Socket] [Charter] : Prop where
  coal [Zoom] {i z o} : Office.Honest i z o → Kiln.Coal o
  hours [Zoom] {i z o} : Office.Honest i z o → Kiln.Hours o

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
