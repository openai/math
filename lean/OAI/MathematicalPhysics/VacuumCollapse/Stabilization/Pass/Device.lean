module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.FoldTime
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTime
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Device
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-!
# Optical meters for the expanding chamber

This is an entirely local construction for the metric on a fixed spatial
ball. To submit observations also on plots of non-periodic metrics we
periodize by compact time averaging. Live means we can read on the ball for
that averaged metric, with the ball regular. Thus we have exact locality on
a slightly larger ball contained in the east window; shutting off outside
the live set merely guarantees this locality property also off that set.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set Filter SmoothBranching.Hb SmoothBranching.Bichar
open scoped Topology ContDiff Matrix.Norms.Elementwise
open Stabilization.Branching.Stab SmoothBranching.Cyl

variable (j : Job)

/-- Fixed footprint in the optical chamber (reversed time). -/
def enclosure : Set (V 4) := {x | rad (sp x) ≤ 0.125}

def viewed (g : Met) : Met := Bank.foldTime j.P (revMet g)

namespace Card

variable (c : Card)

structure Live (g : Met) (u : Knob → ℝ) : Prop where
  reads : c.kit.Accepts j enclosure (viewed j g) (c.knob j u) 0
  metric : MetricOn j.loss enclosure (viewed j g)

/-- Mounting predicate for periodic metrics in the optical chamber coordinates. -/
structure Installed (g : Met) (u : Knob → ℝ) (p : Hb.Program) : Prop where
  mounted : c.kit.Mounted j enclosure g (c.knob j u) p
  target : c.target = c.kit.red j g

open Classical in
def device : EastDevice where
  rows := Pass.rows j
  keys := Pass.keys j
  Live := c.Live j
  val g u := if c.Live j g u then
      send j (score j c.kit c.target (viewed j g) (c.knob j u)) else 0
  update g u := if c.Live j g u then
      (c.kit.scan j (viewed j g) (c.knob j u) 0).update j (viewed j g) (c.knob j u) else id

lemma val_of_live {g u} (h : (c.device j).Live g u) :
    (c.device j).val g u = send j (score j c.kit c.target (viewed j g) (c.knob j u)) := by
  unfold device at *
  exact ite_eq_left h

lemma update_of_live {g u} (h : (c.device j).Live g u) :
    (c.device j).update g u =
      (c.kit.scan j (viewed j g) (c.knob j u) 0).update j (viewed j g) (c.knob j u) := by
  unfold device at *
  exact ite_eq_left h

lemma Installed.congr {j : Job} {c : Card} {g u p u'}
    (h : c.Installed j g u p) (he : EqOn u u' ↑(c.device j).keys) :
    c.Installed j g u' p :=
  { h with mounted := by rw [← c.knob_congr j he]; exact h.mounted }

end Card

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass
