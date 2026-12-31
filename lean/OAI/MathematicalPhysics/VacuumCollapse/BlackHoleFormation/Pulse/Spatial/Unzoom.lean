module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Twin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.Track

/-! # Undoing a conormal zoom estimate on the open wing -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

noncomputable section

open Filter SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Seam

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {d A : Hy ℝ} {p : Hy Pt}

def undoZoom (p z : Pt) : Pt :=
  ((z.t, z.x / p.x - 1 + p.x), z.q)

/-- If x has a nonzero standard limit, a bound on zoomed jets
implies the same for ordinary cylindrical jets. -/
public lemma Twin.unzoom_pt {s : Hy (Bool → Pt → F)} {x : ℝ}
    (h : Twin d k A (fun i y => s i (p.zoom y)) p)
    (hp : Near (𝓝 x) p.x) (hx : x ≠ 0) :
    Twin d k A s p := by
  have c : Center k id p := .id
  have f := (c.fst.snd.visible hp).prod ((Center.const p.x).visible hp)
  have g := f.map (fun z => z.1 / z.2 - 1 + z.2)
    (((contDiffAt_fst.div contDiffAt_snd hx).sub contDiffAt_const).add contDiffAt_snd)
  have j : Center k (undoZoom p) p := (c.fst.fst.prod g.center).prod c.snd
  have he := hp.ev (eventually_ne_nhds hx)
  have e : Ev (undoZoom p p = p) := he.mono fun hx => by
    rw [undoZoom, div_self hx, sub_self, zero_add]
  refine (AuxJet.precomp h e j.jet).congr fun i => ?_
  filter_upwards [he] with _ hx
  refine .of_forall fun z => congrArg (s i) (Prod.ext (Prod.ext rfl ?_) rfl)
  change z.x = p.x * (1 + (z.x / p.x - 1 + p.x) - p.x)
  rw [← add_assoc, add_sub_cancel_right, add_sub_cancel, mul_div_cancel₀ _ hx]

/-- At a finite point away from x=0, also undo the coordinate change. -/
public lemma Twin.unzoom {s : Hy (Bool → AP.Pt → F)} {p₀ : Pt}
    (h : Twin d k A (fun i y => s i (p.zoom y).ap) p)
    (hp : Near (𝓝 p₀) p) (hx : p₀.x ≠ 0) :
    Twin d k A s p.ap := by
  have t := h.unzoom_pt (s := fun i y => s i y.ap) hp.fst.snd hx
  have u := Visible.of_near (k := k) (contDiffAt_fromAP p₀.ap_v_pos)
    (hp.map_nhds continuous_ap.continuousAt)
  refine (AuxJet.precomp t (.of_forall (fromAP_ap _)) u.center.jet).congr fun i =>
    .of_forall (by
      intro _
      filter_upwards [continuousAt_fst.fst.eventually (lt_mem_nhds p.ap_v_pos)] with y hy
      rw [ap_fromAP hy])

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
