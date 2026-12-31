module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DeskSight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.KeyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBComb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.RankOcclusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.CureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.CuffAcross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AccessProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import Mathlib.Tactic.ScopedNS

/-!
# Recovering physical station rank

Cf. Ha5, Xm, Xf2, Hg. The paired playback rank tests are sufficient
to recover both physical regularity through the cap and physical
rank for the pin (when pinned). These are in turn used to preserve calibration
when the new station is sufficiently near one with access.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

section
namespace Stab

open Cal Cyl Ha Set EAlg
open scoped FastInstances

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [PaletteAPI]
  {e : Env} {laser : Bool} {s : Console e.θ} (h : Latch e laser s)
include h

namespace Latch
open scoped Ultra.UPar

/-! ## Twisted tests for physical regularity -/

-- Acceleration acts as a free forcing of the equation in chamber I.

theorem reed [StateAPI] [Ground.RegAPI] [LawAPI] :
    Reed s.setup s.u s.P ⊤ (e.θ.S * 97 / 100) := by
  intro z hz f hf
  obtain ⟨du, hs, hd⟩ := h.playable.circle.force h.ready h.golden.toBasic h.deck.cues.k hz
    (hf 0 le_top).shift (hf 0 le_top).per (fun w n => (hf _ le_top).iso _)
  rw [h.golden.shrink] at hd
  exact ⟨du,
    ⟨hs, fun w => (hd w).1, fun w => (hd w).2.2.1⟩,
    fun w t => ((hd w).2.1 t trivial).1.1, fun w t _ hx => (hd w).2.2.2 t hx⟩

-- The twist test for the allocator uses plays with no acceleration,
-- and the target can be specified in finitely many cells.

omit [PaletteAPI] in
theorem warp [ActAPI] :
    Warp s.setup s.east s.xi s.cap s.u s.v s.P (e.θ.xt / 20) := by
  intro z hz y hy
  let b : ℤ × ℕ → ℂ := fun i => ⟨y.re i.1 i.2, y.im i.1 i.2⟩
  obtain ⟨p, g, dv, ξ, hs, ho⟩ := h.playable.span z hz b
  have hh := h.poised
  have ha : s.allocCx (dv, ξ) = y := by
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
    apply (hs.alloc hh).eq_of_cells hy hh.east.reps_pos (inv_ne_zero hn)
    intro w n i hi
    rw [← hs.output hh]
    rw [ho w (n, i) hi, y.formula w]
    simp [b]
  have hw := hs.west hh hz
  have hi : TwField s.P z (e.θ.S * 97 / 100) (Cx.map Body.u (Cx.map Song.body g)) :=
    ⟨hs.shift_u, fun w => (hw w).per, fun w => (hw w).smooth⟩
  refine ⟨_, dv, ξ, hi.of_le (by unfold Turf.xt; omega),
    ⟨hs.shift, fun w => (hs.east w).per, fun w => (hs.east w).smooth⟩, hs.valid, fun w =>
      ⟨(hw w).canon, (hs.east w).canon, (hw w).solves, (hs.east w).variation, ?_⟩⟩
  rw [← ha]
  exact hs.output hh w

/-! ## Physical station -/

open Render
open scoped ENat

omit [PaletteAPI] in
lemma header : Header e.farm (cap laser) s.site.shell :=
  h.deck.duet.story.posture.header

omit [PaletteAPI] in
lemma turf : e.θ.Valid :=
  h.header.farm.turf

omit [PaletteAPI] in
lemma cap_mem : s.cap ∈ Icc 0.193 0.202 := by
  rw [h.deck.duet.story.cap]
  constructor <;> norm_num

lemma fort : Fort e.θ s.setup s.east s.xi s.cap s.u s.v (e.θ.S * 90 / 100 : ℕ) s.site.P :=
  h.deck.duet.story.period ▸ h.palette.outline.fort

omit [PaletteAPI] in
lemma budget : coreLevel ≤ e.farm.j := by
  rw [coreLevel_eq, baseLevel_eq]
  upar at h.turf.tower

omit [PaletteAPI] in
lemma barrier : 1000000 ≤ ((e.θ.S * 90 / 100 : ℕ) : ℕ∞) := by
  exact_mod_cast show 1000000 ≤ e.θ.S * 90 / 100 from by upar at h.turf.tower

lemma smooth : ContDiff ℝ e.farm.j s.u.uncurry ∧ ContDiff ℝ e.farm.j s.v.uncurry := by
  have hle : (e.farm.j : WithTop ℕ∞) ≤ ↑((e.θ.S * 90 / 100 : ℕ) : ℕ∞) := by
    exact_mod_cast show e.farm.j ≤ e.θ.S * 90 / 100 from by upar at h.turf.tower
  exact ⟨h.fort.hallI.profile.cd.of_le hle, h.fort.hallE.profile.cd.of_le hle⟩

theorem dwells [SiteBridge] [HeaderWorld] [BarrierAPI] [CombAPI] [CureAPI]
    [ActAPI] [StateAPI] [Ground.RegAPI] [LawAPI] :
    Dwells e.farm (cap laser) s.site.shell := by
  let n := 1000500000
  let m := 1000001000
  have hf : FaintCured s.cap s.u s.v s.site.P n m := by
    rw [← h.deck.duet.story.period]
    refine CombAPI.inbound h.turf h.ready.one h.palette.outline.fort
      ?_ ?_ ?_ ?_ h.reed h.warp ?_ ?_
    · decide +revert
    · decide +revert
    · unfold n; upar at h.turf.tower
    · apply Nat.cast_le.mpr; unfold n; upar at h.turf.tower
    · unfold n; upar at h.turf.tower
    · unfold n Turf.xt; upar at h.turf.tower
  have hd : (coreLevel : WithTop ℕ∞) ≤ e.farm.j := by exact_mod_cast h.budget
  have hr : Render.Reg (cut s.cap) s.site.p s.site.g :=
    CureAPI.reg h.cap_mem h.header.p_pos
      (by unfold n; rw [baseLevel_eq]; decide) (by unfold m; rw [baseLevel_eq]; decide)
      h.deck.duet.story.mantle h.header.base h.header.echo (h.header.isCd.of_le hd)
      (h.header.damped.of_le h.budget) (h.deck.duet.story.cap.symm ▸ h.deck.cues.witness)
      h.fort.hallI.periodic h.fort.hallE.periodic (h.smooth.1.of_le hd) (h.smooth.2.of_le hd)
      (h.fort.clear h.barrier).2.2 hf
  refine Dwells.of_reg h.header (hr.mono ?_ ?_)
  · rw [h.deck.duet.story.cap]
    refine .inl ⟨⟨cut_pos _, cut_lt_one ?_⟩, cut_pos _, cut_lt_one ?_⟩ <;>
      cases laser <;> norm_num [cap]
  rw [h.deck.duet.story.cap]
  apply cut_strictMonoOn.monotoneOn <;> cases laser <;> norm_num [cap]

/-! ## A physical tangent -/

local notation "U" => Ground (Ten ℝ)

omit h [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [PaletteAPI] in
lemma profile {u : U} {P : ℝ} {k j : ℕ} (hu : Texture P k u) (hj : j < k) :
    Profile j u :=
  ⟨by simpa using hu.twField.cd hj 1, fun _ => hu.per _ trivial⟩

theorem tangent [BarrierAPI] [ActAPI] (pin : e.pinned = true) :
    ∃ du dv : U, ContDiff ℝ e.farm.j du.uncurry ∧ ContDiff ℝ e.farm.j dv.uncurry ∧
      Function.Periodic du s.site.P ∧ Function.Periodic dv s.site.P ∧
      DCuff s.u s.v du dv ∧ VacVariation s.cap s.u s.v du dv ∧
      s.cmd.device.dScale s.E s.P (s.dE dv) = 1 := by
  obtain ⟨entry, g, dv, hh, -, ho⟩ := h.playable.joint 0
    (fun | .pin => 1 | _ => 0)
  have hs := h.poised
  have hw := hh.west hs
  have he := hh.east
  have hz : s.east.readA dv + entry.2.1 = 0 :=
    (hh.valid_output hs).eq_of_cell Setup.valid_zero hs.east fun n i hi =>
      ho _ (Run.mem_board_alloc hi)
  have hi : Texture s.P (e.θ.S * 97 / 100) g.u :=
    ⟨hw.smooth, hw.per, hh.periodic_u⟩
  have ho' : Texture s.P (e.θ.xt / 20) dv :=
    ⟨he.smooth, he.per, hh.periodic⟩
  have hj : e.farm.j < e.θ.xt / 20 := by unfold Turf.xt; upar at h.turf.tower
  have hi := hi.mono (n := e.θ.xt / 20) (by unfold Turf.xt; omega)
  have hl : 500 < e.θ.xt / 20 := by unfold Turf.xt; upar at h.turf.tower
  have hv := h.fort.tangent h.barrier (profile hi hl) (profile ho' hl)
    (hi.mono hl.le).iso (ho'.mono hl.le).iso hw.solves he.variation hz
  rw [← h.deck.duet.story.period]
  exact ⟨_, _, (profile hi hj).cd, (profile ho' hj).cd, hi.periodic, ho'.periodic,
    h.fort.pair.dcuff he.variation, hv.2.2, ho _ ((pin_mem_board _ _).mpr (h.keyed.pinned.trans pin))⟩

/-! ## Physical rank -/

open scoped Matrix.Norms.Elementwise

omit h [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [PaletteAPI] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Step.transfer {g g' v v' : Bichar.Met} {W : Set (V 4)}
    (h : Pin.Step g v W) (hg : EqOn g g' (interior W)) (hv : EqOn v v' (interior W)) :
    Pin.Step g' v' W where
  sliced _ hx := hg hx ▸ h.sliced _ hx
  symm _ hx := hv hx ▸ h.symm _ hx
  cd _ hx := (h.cd _ hx).congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun _ hy => (hg hy).symm)
  cd_var _ hx := (h.cd_var _ hx).congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun _ hy => (hv hy).symm)

lemma periodic_I : Function.Periodic s.I (tx s.P 0) := by
  intro x
  apply congrArg Reduced.decode
  have he : sp (x + tx s.P 0) = sp x := by ext; simp [sp]
  simp [Ground.uncurry, h.palette.outline.fort.hallI.periodic _, he]

variable [Pin.DeviceAPI] [KeyAPI]

lemma pin_ok (pin : e.pinned = true) {du dv : U} {v : Fabric}
    (hv : DMantle s.cap s.u s.v v du dv)
    (ha : s.cmd.device.dScale s.E s.P (s.dE dv) = 1)
    (hs : Pin.Step s.site.e (ge v) (Pin.cage e.K)) :
    s.cmd.device.dRead s.site.e s.site.P (ge v) ≠ 0 := by
  obtain ⟨hs', hz⟩ := KeyAPI.stereo h.deck.duet.story h.deck.cues.marks h.keyed h.periodic_I
  have hc := h.deck.duet.story.cover
  have hg : EqOn s.site.e s.E (interior (Pin.cage e.K)) :=
    fun _ hx => (hc.agreeE _ (interior_subset hx)).eq_of_nhds
  have he : EqOn (ge v) (s.dE dv) (interior (Pin.cage e.K)) :=
    fun _ hx => hv.e _ (hc.east (interior_subset hx))
  have hs'' := hs.transfer hg he
  rw [(hz.centered pin).dScale_eq (hs'.shape_pos pin).ne' hs''] at ha
  have hd := (h.keyed.centered pin)
  rw [hs'.state pin, ← h.deck.duet.story.period] at hd
  rw [← h.deck.duet.story.period, hd.dRead_congr (hz.centered pin) hs hs'' hg he]
  intro hz
  rw [hz, zero_div] at ha
  exact zero_ne_one ha

theorem ranked [SiteBridge] [RetractAPI] [BarrierAPI] [CureAPI] [ActAPI]
    (hd : Dwells e.farm (cap laser) s.site.shell) :
    Qualified e.zone s.site.p s.site.g := by
  intro pin
  obtain ⟨du, dv, hi, he, hpi, hpe, hc, hv, ha⟩ := h.tangent pin
  have hm := hc.dmantle (h.cap_mem.2.trans (by norm_num))
  have hp := echo_dPlant h.fort.hallI.periodic h.fort.hallE.periodic hpi hpe
  have hh := isCd_dPlant (by exact_mod_cast (le_top : (e.farm.j : ℕ∞) ≤ ⊤))
    h.smooth.1 h.smooth.2 hi he
  have hhigh : (101 * e.θ.M : WithTop ℕ∞) ≤ e.farm.j := by
    exact_mod_cast show 101 * e.θ.M ≤ e.farm.j from by upar at h.turf.tower
  have h3 : (3 : WithTop ℕ∞) ≤ e.farm.j := by
    exact_mod_cast show 3 ≤ e.farm.j from by upar at h.turf.tower
  have h2 : (2 : WithTop ℕ∞) ≤ e.farm.j := le_trans (by decide) h3
  have hz := h.header.farm.proper
  refine hd.stage.ranked_of_tangent hz (h.keyed.tangent pin) (h.keyed.centered pin)
    (h.header.isCd.of_le hhigh) hp (hh.of_le hhigh) ?_
    (h.pin_ok pin hm ha (hd.stage.floor.pin_step hz (hh.of_le h3)))
  refine ((CureAPI.var_iff h.cap_mem h.deck.duet.story.mantle h.header.base
    (h.header.isCd.of_le h2) (h.smooth.1.of_le h2) (h.smooth.2.of_le h2)
    hm (hh.of_le h2) (hi.of_le h2) (he.of_le h2)).mpr hv).mono ?_
  rw [h.deck.duet.story.cap]
  apply cut_strictMonoOn.monotoneOn <;> norm_num

end Latch

omit h

public theorem makeSightAPI [SiteBridge] [HeaderWorld] [BarrierAPI] [CombAPI] [CureAPI]
    [ActAPI] [StateAPI] [Ground.RegAPI] [LawAPI] [KeyAPI] [Pin.DeviceAPI]
    [Render.RetractAPI] :
    SightAPI where
  gain h := ⟨h.dwells, h.ranked h.dwells⟩

end Stab
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.makeSightAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
