module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.LawProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.LowReceipt
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarToWave
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.FarCrossing
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Follow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Upgrade
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Err.StrataLemmas
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Assembly of the end estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Far
open SmoothBranching

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching.CEFE Backend

variable {d : Drum} {N : ℕ} {ε : Hy ℝ} {θ : Bool}

variable (L : Backend.System)

private lemma physical [Gauge.Ctrl] (spec : Spec (preset L)) (s : Sheet d) (v : s.MoreValid) :
    (preset L).Physical s.wave := by
  obtain ⟨δ,hδ,h⟩ := spec.eqAt
  refine ⟨min δ 0.2, lt_min hδ (by norm_num), ?_⟩
  intro i z hx hp hb
  have gauge := Hist.MoreValid.far v z.property z.property.1.1 (lt_min_iff.mp hx).2.le
  refine ⟨Spin.ofTwoL ∘ s.h.errW, s.h.errA, ?_, s.represents_errA, ?_⟩
  · exact ⟨fun y => Spin.ofTwoL.contDiff.contDiffAt.comp y.val (s.represents_errW.cd y),
      fun _ => rfl⟩
  rw [s.wave_q]
  exact h s.valid z.property (d.good.unique d.pos z.val z.property)
    (gauge.filter_mono nhdsWithin_le_nhds) (d.good.x_pos z.property)
    (lt_min_iff.mp hx).1 (lt_min_iff.mp hp).1 (lt_min_iff.mp hb).1

private lemma deliver {t : d.Time} {e : Err d} {w : Wave d (V 4) Spin (Frm TAlg)}
    (h : e.Far N ε θ t) (hu : w.u = e.spin) (ha : w.a = e.a) :
    (preset L).Costs w N ε θ t where
  u l := by
    rw [hu]
    exact (h.w l).transfer (fun _ _ hf => hf.map Spin.ofTwoL)
  v l := by rw [Law.v, hu]; exact h.rest l
  a l := by rw [ha]; exact h.a l
  deep l := by rw [Law.deep, ha]; exact h.deep l

variable (c : Ctx) {t : c.d.Time}

private lemma rest : (preset L).v c.wave = c.err.rest := by
  rw [Law.v, c.wave_u]; rfl

private lemma return_costs [CartanAPI]
    (h : (preset L).Costs c.wave N ε θ t)
    (peak : (preset L).Peak c.wave N ε θ t) :
    c.err.Far N ε θ t where
  w l := by
    have hw : c.err.spin.map Spin.toTwoL = c.err.w :=
      Jet.ext fun z => Spin.toTwo_ofTwo (c.isWeyl z)
    rw [← hw, ← c.wave_u]
    exact (h.u l).transfer (fun _ _ hf => hf.map Spin.toTwoL)
  rest l := by rw [← rest L c]; exact h.v l
  a := h.a
  deep := h.deep
  peak := peak

private lemma make_pair (spec : Spec (preset L)) [Gauge.Ctrl] (driver : c.Feedback)
    (budget : c.err.Far c.N c.ε θ t)
    (param : c.err.Param c.ε true t)
    (budget' : c.s'.err.Far (c.N+20) 1 true t)
    (param' : c.s'.err.Param 1 true t) :
    (preset L).Pair c.s.wave c.s'.wave c.N c.ε θ t := by
  have b := budget'.monoOrder (Nat.le_add_right ..)
  exact Law.pair c.large c.pos c.tiny c.wall spec.good
    (physical L spec _ driver.left) (physical L spec _ driver.right)
    (deliver L budget c.wave_u c.wave_a) (deliver L b rfl rfl)
    budget.peak b.peak (c.wave_param param) (c.s'.wave_param param' c.refTiny')

public theorem estimateAPI [CartanAPI] [Model.Solution] :
    EstimateAPI where
  close c t driver init budget compact param budget' param' := by
    obtain ⟨L,spec⟩ := exists_law
    have pair := make_pair L c spec driver budget param budget' param'
    have apron (l : Level) : c.err.Apron c.N c.ε true t l :=
      (compact l).localize fun _ h => h.1
    obtain ⟨costs, peak⟩ := pair.upgrade (deliver L init c.wave_u c.wave_a)
      (c.wave_param param) (deliver L budget' rfl rfl) budget'.peak
      (fun l => by
        change Edge c.wave.u _ _ _ _ _
        rw [c.wave_u]
        exact Err.edge_spin (apron l))
      (fun l => by
        change Edge ((preset L).v c.wave) _ _ _ _ _
        rw [rest]
        exact (Err.edge_w (apron l)).map (fun _ _ => Err.cap_rest))
      (fun l => Err.edge_a (apron l))
      (fun l => (Err.edge_a (apron l)).map (fun _ _ => Err.cap_deep))
    exact return_costs L c costs peak
  receipt c driver budget param budget' param' central := by
    obtain ⟨L,spec⟩ := exists_law
    have pair := make_pair L c spec driver budget param budget' param'
    exact pair.receipt rfl c.s.radial_p c.s'.radial_p c.s.radial_q c.s'.radial_q
      (fun u v => funext fun i => (spec.R_LE u v i).2)
      (fun _ _ => rfl) (fun _ _ => rfl) central

end Kerr.Far
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Far.estimateAPI
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
