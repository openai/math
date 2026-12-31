module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Radii
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Canonical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Drum.Flat.Leaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Mission.Shoal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.ReferenceAPI

/-!
# Travel in the theater

Putting the geometry together; the diffraction theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Mission

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

open WJ Ultra Stab.Laser Stab.Laser.Focus
open Filter Gauge MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Port Stab.Laser.Ray

variable {m : Mission}

lemma sextant [Stage.Setup] [Radii] (u : m.Input) : m.Sextant := by
  have c := u.online.climate
  have v := (Stage.Setup.core u.online u.has).pier
  have e (n : Ev m.Home) := u.all.clear _ (u.has.and n)
  refine ⟨?_,c.toFair,c.rig,u.price,u.time,fun n =>
    (v.launch n).mono_budget (Budget.base_le _), e, ?_, ?_⟩
  · have g := c.toFair.H_huge u.has
    have a : Ev (1 ≤ m.site.H m.i) := by ugrow [g.pos,g.one_strict]
    have d : Ev (m.k.K⁻¹ < m.deck.gap) := by simp only [gap]; ugrow [u.price.info]
    have b : Ev (m.Home → m.radar.Pair) :=
      ev_imp.mpr fun n => (e n).globe.tuning.pair
    filter_upwards [c.rig.good,u.has,a,u.rim,m.k.K_pos,d,v.core,b]
      with _ good has h r k d w b
    exact ⟨good,has,h,r,k,d,⟨fun _ => w.star.launch_time,fun _ => w.star.launch_face⟩,b⟩
  · intro x b
    obtain ⟨p,f⟩ := ev_exists.mp b.left
    rcases Radii.lane m.l c m.b m.i p x f.left with h | ⟨z,r⟩
    · exact h.mono m.l.level_le_sub
    · exact False.elim (ev_not.mp b.right (filter_all _ =>
        ⟨_,_,¡u.has,¡r.right.left,(¡r.right.right).trans (by norm_num [Way.L]),¡r.left⟩))
  · intro z r
    have d := Radii.box m.l c m.b m.i z (u.has.and r)
    exact ⟨d.1.mono m.l.level_le_sub,d.2.mono m.l.level_le_sub⟩

lemma equipped [Stage.Setup] [Radii] [Canonical] [ReferenceAPI] (u : m.Input) : m.Kit := by
  have s : m.Atlas :=
    ⟨sextant u,u.canon,Canonical.bounds m.th u.online m.b m.P u.canon⟩
  have t := ReferenceAPI.bounds m.th u.online m.b m.P u.canon
  refine { s.toCharts u, s with input := u, lowSea := ?_, lowBay := ?_ }
  · intro x b
    have d := (t.outer _ ((s.in_field b.left).and b.right)).cost.val
    exact fstNorm (sndNorm d)
  · intro y b
    have d := (t.radar m.i (u.has.and b.left) _ (s.clear b.left) y (tinyBox b)).cost.value
    exact fstNorm (sndNorm d)

public theorem diffraction [Stage.Setup] [Radii] [Canonical] [ReferenceAPI] :
    Travel.Diffraction where
  solve _ u := (equipped u).solve_of_flat (fun _ h => Drum.Flat.run h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.Travel.Mission.diffraction

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Travel.Mission
