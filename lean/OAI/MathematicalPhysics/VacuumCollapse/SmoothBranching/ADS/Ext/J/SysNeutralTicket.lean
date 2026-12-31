module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralDock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysSeats
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Reset

/-!
# The neutral ticket

See ADS, "Stationary data and the neutral equations", and `Trainer.Neutral`.
Here we spell out what it means for a pilot-jump configuration to admit
a trained neutral solution.

Where this fits:

* Training needs only the Alliance properties of this condition.
* To progress to the full junction system we need to unpack actual
  neutral data and solutions. We thus export `NeutralTheory`: from
  training to a choice of catalog and all ticket data and controls.

Our neutral equations:

* Use the unloaded equations with DC inputs and pattern charges.
* Measure only with no shift-degree and with pure locking (no probes).
* Then impose vanishing of the remaining soft jump (with high script)
  and payment per power (secular) through a high price tolerance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped FastAdd

variable [Request] [Design] [Forecast] [ResetKit]

open Pod

namespace Book

variable [Zoom]

/-- The neutral mask. -/
def neutralMask (b : Book) (d : Degree Empty) (m : Ink b.Wave) : KC :=
  open Classical in if d.grade .shift = 0 ∧ b.Pure m then 1 else 0

namespace Dock

variable {b : Book} (r : b.Dock) (s : Stage) (G : Rest)

/-- Actual station jump, without the Penrose rescaling.
See `Trainer.Report` for its properties. -/
def flash : Metric :=
  Reset.real (ResetKit.full s G r.width r.badge)

/-- The input reset at a neutral solution. -/
def reset : MF :=
  penF s.α (ResetKit.brief s G r.badge)

def row : Row b :=
  dcRow b (fun a => r.amp a.2) r.vel (r.reset s G) r.script

/-- Which unloaded solve at a neutral solution. -/
def tree : Tree Empty b :=
  cold s G b (b.carrier s G) (b.micro s) (r.row s G)

/-- The neutral equations readout. -/
def invoice (cap : ℕ) : Bill b :=
  (r.tree s G).tally cap b.neutralMask

def jump : Soft.Ribbon :=
  (r.invoice s G s.shelves).jump 0

def payroll (i : b.Wave) : K :=
  ((r.invoice s G s.shelves).pay 0 (1, i)).re / r.power i

end Dock

/-- Equations in a form for using the solution:
pass to other caps and don't divide by power. -/
structure Cleared (s : Stage) {b : Book} (p : Bill b) : Prop where
  jump (i) : Price (s.fy (s.v 231.99)) (p.jump i)
  pay (i) : Price (s.fy (s.v 231.99)) (p.pay i)

end Book

variable [Casting]

namespace Seats

variable [Zoom]

structure Station (S : Seats) (s : Stage) (G : Rest) (w : ℝ)
    (t : Anchor.Step) (j : Metric) (r : S.Dock) : Prop where
  aboard : S.Aboard s w none r
  flash : r.flash s G = j
  mesh (i) : IntK ((S.carrier s G i + r.vel i) / s.mesh)
  quiet : t = .solo → r.script = 0
  jump : Price (s.fy (s.v 231.992)) (r.jump s G)
  pay : Price (s.fy (s.v 231.992)) (r.payroll s G)
  cleared (cap : ℕ) :
    s.m.v 233 ≤ cap → cap ≤ s.shelves → Book.Cleared s (r.invoice s G cap)

end Seats

open Trainer (Neutral)

@[instance_reducible] def neutral : Neutral where
  legal s G w t j := ∃ S : Seats, S.Ready s G t ∧ ∃ r, S.Station s G w t j r

class NeutralTheory [Neutral] : Prop where
  collect [Zoom] {s G w t j} : Trainer.Eligible s G w → Neutral.legal s G w t j →
    ∃ S : Seats, S.Ready s G t ∧ ∃ r, S.Station s G w t j r

theorem neutral_theory : @NeutralTheory _ _ _ _ _ neutral :=
  @NeutralTheory.mk _ _ _ _ _ neutral (fun _ h => h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.neutral SmoothBranching.ADS.Ext.J.neutral_theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
