module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeMonitor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserVenue
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Story
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Setting up a wedge

Preliminary geometric checks at the stations: close slots and boundary
outflow metrics.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
namespace Wedge
open SmoothBranching SmoothBranching.Wedge
open Branching.Stab SmoothBranching.Stab Branching.Ultra SmoothBranching.Ultra Set Branching.EAlg SmoothBranching.EAlg

open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

variable [Cusp.Engine]

section

variable {θ : Turf} {s : Show θ} {τ : Hy (Take θ)}

lemma monitor_closeSlots (h : s.On) (hn : s.Near τ) :
    CloseSlots s.ref τ.rates τ.frame where
  rates := little_one_iff.mp hn.rates
  diff := hn.differentiable_frame h
  value t := (hn.frame_close h t).1
  derivative t := (hn.frame_close h t).2

lemma monitor_honed (h : s.On) (hτ : Ev τ.On) (hn : s.Near τ)
    (hw : EqOn s.site.i s.I {x | sp x ∈ Ha.ki})
    {x : Hy (V 4)} (hx : Ev (x ∈ s.ref.chamber)) :
    Honed s.ref τ.view τ.I x where
  close := by
    have e : Ev (s.ref.g x = s.I x) := hx.mono fun hx => hw hx.2
    intro g
    exact hn.I_close h x (g.trans (.of_ev_eq (e.mono fun e => by rw [e])))
  symm := .of_forall (Reduced.decode_sym _)
  aligned _ := by
    refine ⟨τ.frame, τ.I, monitor_closeSlots h hn, .of_forall (.refl ..), ?_, ?_, ?_⟩
    · exact hτ.mono fun h => (h.aligned.hasDerivAt _).deriv
    · simp; exact .zero
    · intro y _
      have q := Take.monitor_levels h.valid
      exact ⟨hn.I_jet h (q.1.trans_le q.2.1) y, .of_forall (Reduced.decode_sym _)⟩

end

lemma makeVocalGeometryAPI [Gear.Climate] [Gear.ClimateAPI] : VocalGeometryAPI where
  closeSlots h _ := monitor_closeSlots h
  honed := monitor_honed
  of_const {_} {_} {_} {r} h hw hm {_} hQ hb hc :=
    { built := hm
      west := hw
      base := ⟨r, h, .of_forall ⟨h.off, funext fun n => h.warm.laws.zero n n.property⟩⟩
      on := .of_forall h.on
      near := .refl _
      wires := h.wires_bound
      tape := .const _ _ hQ _ hb hc }

/-! ## Existence for rendered stations -/

open Filter Cal

variable [SiteCore] [SiteData] [Gear.Climate] [Tracks] [Stage] [StoryAPI] [LatchAPI]
  [PaletteAPI] [PaletteGearAPI] [VocalGeometryAPI]

private lemma rendered_vocal {e : Env} {laser : Bool} {s : Show e.θ}
    (r : Rendered e laser s) {M : Mold} (h : M.Built s.ref)
    (hc : Clears s.rates M.lo s.tape) :
    Vocal s s.toTake M := by
  obtain ⟨_, ht⟩ := r.bare.exists_tuned
  obtain ⟨_, hQ, hb⟩ := r.built.exists_box
  exact .of_const ht (fun {_} => r.bare.story.mantle.i _) h hQ hb hc

theorem makeStageAPI [ReferenceAPI] [HeaderFace] [Mold.ConstructionAPI] : StageAPI where
  vocal := rendered_vocal
  exists_vocal r := by
    have h := r.bare.story
    obtain ⟨_, hQ, hb⟩ := r.built.exists_box
    filter_upwards [h.posture.header.exists_mold h.framed] with hi hhi
    filter_upwards [eventually_lt_atBot (-5 : ℝ), clears_eventually hQ h.aligned.valid.weights]
      with lo hl hc ε he
    obtain ⟨M, hm, rfl, rfl, hr, hR, ht, hcap⟩ := hhi _ hl _ he
    exact ⟨M, rendered_vocal r hm (hc.self_of_nhds _ hb), rfl, rfl, hr, hR, ht, hcap⟩

end Wedge
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.makeStageAPI

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.makeVocalGeometryAPI

section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

/-! ## Laser: choosing one wedge for the campaign -/

open Branching.Wedge SmoothBranching.Wedge Filter Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Album.Base
open Port.Control.Base (show0)
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.Weyl.Fast

variable [Keys] [Album.Base] [Base] [Layout]

@[instance_reducible, expose] def makePlan : Plan where
  mold e :=
    letI : Nonempty Mold := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
    Classical.epsilon (Plan.Fits e)

variable [Cusp.Engine] [Gear.Climate] [Stage] [Wedge.StageAPI]
variable [Tracks] [Requested] [Layout.Basic] [Album.Media] [RenderBaseAPI]

theorem makePlanAPI : @Plan.API _ _ _ _ makePlan _ := by
  let := makePlan
  constructor
  intro e he
  apply Classical.epsilon_spec (p := Plan.Fits e)
  have prep := StageAPI.exists_vocal (RenderBaseAPI.rendered he)
  have on : (show0 e).On := by
    obtain ⟨_, h⟩ := prep.exists
    obtain ⟨_, h⟩ := h.exists
    obtain ⟨M, v, -⟩ := h 1 one_pos
    exact v.base_on
  have hw := on.aligned.valid.weights
  have album := Album.good he
  have cost := Layout.Basic.cost_pos he
  have hp := lt_trans (add_pos cost (by norm_num)) album.roomy
  have hq : 0 < venue e + 4 := add_pos hp (by norm_num)
  obtain ⟨C, hc⟩ := box_longitude hq hw
  obtain ⟨hi, ⟨h, hi₁⟩, hi₂⟩ :=
    ((prep.and (eventually_gt_atTop (Layout.cost e))).and (eventually_ge_atTop (C + 5))).exists
  obtain ⟨lo, ⟨h, lo₁⟩, lo₂⟩ :=
    ((h.and (eventually_lt_atBot (-Layout.cost e))).and (eventually_le_atBot (-C - 5))).exists
  obtain ⟨M, v, rfl, rfl, hr, hR, ht, hcap⟩ :=
    h _ (lt_min (Layout.Basic.eps he) (half_pos on.reg.pos))
  refine ⟨M, v.built, hi₁, lo₁, (lt_min_iff.mp hr).1, (lt_min_iff.mp hR).1,
    (lt_min_iff.mp hr).2, ht.mono (min_le_left ..), hcap, hp, ?_, ?_⟩
  · intro y hy
    have pos := rho_pos_box hq hw hy
    have b := abs_le.mp (hc.self_of_nhds y hy)
    refine ⟨pos, ?_, b.2.trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hi₂) pos.le)⟩
    apply (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp lo₂) pos.le).trans
    rw [neg_mul]
    exact b.1
  · rw [← album.base]
    exact Band.tsupport_tape album.box

end Stab.Laser
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.makePlan Stabilization.Branching.Stab.Laser.makePlanAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
