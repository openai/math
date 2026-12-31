module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeskSight
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.KeyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBComb
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Acoustic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamMotion
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CuffAcross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import Mathlib.Tactic.ScopedNS
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Recovering physical station rank

The paired playback rank tests recover physical regularity.
At a latched station we can also solve for target device outputs
by a high-regularity physical vacuum tangent: assign only those
readings in a joint periodic test. Higher regularity of the expanding
response is automatic. These facts allow passing from one calibration
to another.
-/

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Cal Branching.Cyl SmoothBranching.Cyl Branching.Ha SmoothBranching.Ha _root_.Set Branching.EAlg SmoothBranching.EAlg
open scoped SmoothBranching.FastInstances

/-! ## Regularity -/

local notation "U" => Ground (Ten ℝ)

open Ha.Mantle in
lemma full_eq {u v : U} {g : Fabric} {r : ℝ} (hr : r ∈ Icc 0.18 0.203)
    (h : Mantle r g u v) (h0 : g 0 = 0) : g = strip u v := by
  have h' : Mantle r (strip u v) u v :=
    (h.cuff (le_trans (by norm_num) hr.1)).mantle hr.2
  rw [mantle_iff] at h h'
  funext x
  by_cases hx : x = 0
  · rw [hx, h0, strip, glue_origin]
  rcases pair_cover hx (r := 0.133) (by norm_num) (by norm_num) with ⟨hd, hi⟩|⟨hd, he⟩
  · rw [← ofI_toI hd]
    exact mv_inj (rawFrame_det _ _) ((h.i _ hi).symm.trans (h'.i _ hi))
  · have hk : sp (toF x) ∈ ke r :=
      ⟨le_trans (by norm_num) he, (radF_lt _).le.trans hr.1⟩
    rw [← ofF_toF hd]
    exact mv_inj (rawFrame_det _ _) ((h.e _ hk).symm.trans (h'.e _ hk))

lemma profile {u : U} {P : ℝ} {k j : ℕ} (hu : Texture P k u) (hj : j < k) :
    Profile j u :=
  ⟨by simpa using hu.twField.cd hj 1, fun _ => hu.per _ trivial⟩

variable [SiteCore] [SiteData] [Cusp.Engine] {e : Env} {laser : Bool}

lemma Decking.coat {s : Show e.θ} (h : Decking e laser s)
    {j : ℕ} (hj : j ≤ 98 * e.θ.S / 100) :
    IsCd j s.site.g ∧ ContDiff ℝ j s.u.uncurry ∧ ContDiff ℝ j s.v.uncurry := by
  have p := h.duet.play
  have q := h.duet.union
  have i : Texture s.P e.θ.sound s.u := ⟨p.sound, p.per, p.period⟩
  have w : Texture s.P e.θ.pitch s.v := ⟨q.iso, q.per, q.period⟩
  have a := (profile i (hj.trans_lt (by unfold Turf.sound; upar at p.valid.tower))).cd
  have b := (profile w (hj.trans_lt (by
    unfold Turf.pitch Turf.sound Turf.cash
    upar at p.valid.tower))).cd
  have h0 := h.duet.story.display.at_zero
  refine ⟨⟨h0, fun hx => ?_⟩, a, b⟩
  rw [full_eq (by rw [h.duet.story.cap]; constructor <;> norm_num) h.duet.story.mantle h0]
  exact (Mantle.tendsCAt_strip (l := pure ()) (WithTop.coe_le_coe.mpr le_top) hx
    (fun _ => a.contDiffAt.tendsCAt) (fun _ => b.contDiffAt.tendsCAt)).contDiffAt

variable [Tracks] [PaletteAPI] {s : Console e.θ} (h : Latch e laser s)
include h

namespace Latch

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

open SmoothBranching.Render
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
  obtain ⟨cg, ci, ce⟩ := h.deck.coat (h.budget.trans (by upar at h.turf.tower))
  have hr : Render.Reg (cutAll s.cap) s.site.p s.site.g :=
    CureAPI.reg h.cap_mem h.header.p_pos
      (by unfold n; rw [baseLevel_eq]; decide) (by unfold m; rw [baseLevel_eq]; decide)
      h.deck.duet.story.mantle h.header.base h.header.echo cg
      (h.header.damped.of_le h.budget)
      h.fort.hallI.periodic h.fort.hallE.periodic ci ce
      (h.fort.clear h.barrier).2.2 hf
  exact Dwells.of_reg h.header (hr.at_full (cutAll_pos _) (cutAll_pos _))

/-! ## A physical tangent -/

local notation "j" => (969 * e.θ.S / 1000 : ℕ)

theorem high_tangent [BarrierAPI] [ActAPI] [Extension.API] [Extension.Coupling]
    [KeyAPI] [MR.IsoAPI] [CureAPI]
    (b : ℕ → ℝ) :
    ∃ v dk, CapTangent 2 s.site.p j s.site.g v ∧
      EqOn (s.cmd.device.dval s.site.e s.cmd.knobs (geP v) dk) b ↑s.cmd.device.rows := by
  obtain ⟨entry, g, dv, hh, -, ho⟩ := h.playable.joint 0
    (fun | .pin i => b i | _ => 0)
  have hs := h.poised
  have hw := hh.west hs
  have he := hh.east
  have hz : s.east.readA dv + entry.2.1 = 0 :=
    (hh.valid_output hs).eq_of_cell Setup.valid_zero hs.east fun n i hi =>
      ho _ (Run.mem_board_alloc hi)
  have hi : Texture s.P (e.θ.S * 97 / 100) g.u :=
    ⟨hw.smooth, hw.per, hh.periodic_u⟩
  have hv : Texture s.P (e.θ.S * 97 / 100 - 1000) dv :=
    ⟨Acoustic.boost h hh, he.per, hh.periodic⟩
  have hi := hi.mono (Nat.sub_le _ 1000)
  -- Linearly cleared pair, since allocator outputs vanish.
  have hl : 500 < e.θ.S * 97 / 100 - 1000 := by upar at h.turf.tower
  have ht := h.fort.tangent h.barrier (profile hi hl) (profile hv hl)
    (hi.mono hl.le).iso (hv.mono hl.le).iso hw.solves he.variation hz
  have hm := (h.fort.pair.dcuff he.variation).dmantle (h.cap_mem.2.trans (by norm_num))
  -- High regularity, echo and linear vacuum after gluing.
  have hj : j < e.θ.S * 97 / 100 - 1000 := by upar at h.turf.tower
  have h2 : (2 : WithTop ℕ∞) ≤ j := by exact_mod_cast show 2 ≤ j from by upar at h.turf.tower
  have ci := (profile hi hj).cd
  have cv := (profile hv hj).cd
  obtain ⟨cg, a, d⟩ := h.deck.coat («j» := j) (by upar at h.turf.tower)
  have cd := isCd_dPlant (WithTop.coe_le_coe.mpr le_top) a d ci cv
  rw [h.deck.duet.story.period] at hi hv
  have hp := echo_dPlant h.fort.hallI.periodic h.fort.hallE.periodic hi.periodic hv.periodic
  have vac := (CureAPI.var_iff h.cap_mem h.deck.duet.story.mantle h.header.base
    (cg.of_le h2) (a.of_le h2) (d.of_le h2) hm (cd.of_le h2)
    (ci.of_le h2) (cv.of_le h2)).mpr ht.2.2
  refine ⟨_, entry.2.2, ⟨hp, cd, vac.of_full (cutAll_pos _)⟩, ?_⟩
  have hc := h.deck.duet.story.cover
  refine EqOn.trans (h.keyed.east.works.dval_congr hc.agreeE (fun _ _ => rfl)
    (fun _ hx => hm.e _ (hc.east hx)) (fun _ _ => rfl)) ?_
  exact fun i hx => ho _ ((pin_mem_board ..).mpr hx)

end Latch

omit h

public theorem makeSightAPI [SiteBridge] [HeaderWorld] [BarrierAPI] [CombAPI] [CureAPI]
    [ActAPI] [StateAPI] [Ground.RegAPI] [LawAPI] [KeyAPI]
    [Extension.API] [Extension.Coupling] [MR.IsoAPI] : SightAPI where
  gain h := h.dwells
  tangent h := h.high_tangent
  cd h := (h.coat le_rfl).1

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.makeSightAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
