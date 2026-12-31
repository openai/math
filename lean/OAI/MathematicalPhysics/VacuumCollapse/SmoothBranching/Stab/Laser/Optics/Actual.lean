module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.Crossings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.CureAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.TakeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.CuffAcross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak

/-!
# The actual station after tuning

We establish vacuum, damping and witness sufficiency for the tuned
playback. See Ho.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Ultra
open Wedge Ray EAlg Port.Control Port.Control.Base
open Album.Base (zero beam venue)
open scoped Topology ContDiff FastInstances

open Cal Cyl Bichar
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

def dome := {x ∈ domI | rad (sp (toI x)) < 0.133}

lemma open_dome : IsOpen dome := isOpen_iff_mem_nhds.mpr fun _ hx =>
  (isOpen_domI.eventually_mem hx.1).and
    ((continuous_rad.comp continuous_sp).continuousAt.comp (contDiffAt_toI hx.1).continuousAt
      (gt_mem_nhds hx.2))

lemma mem_dome {x} (hx : x ∈ X) (hl : lat x ≤ cut 0.127) : x ∈ dome := by
  have hd := mem_domI_of_lat hx (hl.trans_lt (cut_lt_one (by norm_num)))
  exact ⟨hd, ((lat_ofI_le (b:=0.127) (radiusAt_half.le.trans (by norm_num))).mp
    (by rwa [ofI_toI hd])).trans_lt (by norm_num)⟩

private abbrev invWest := (atlas .i).inverse toI

private lemma west_at [ChangeAPI] {g : Fabric} (hl : Live g) (hb : Cyl.Base g)
    {x} (hx : x ∈ dome) : invWest.At (met g) (gi g) x := by
  rw [← ofI_toI hx.1]
  exact (hl.atlas_at _ (hb.face_i (hx.2.le.trans (by norm_num)))).inverse
    (show ContDiffAt ℝ 2 toI (ofI (toI x)) by
      rw [ofI_toI hx.1]; exact (contDiffAt_toI hx.1).of_le (by decide))
    (.of_forall toI_ofI)

private lemma west_ready [ChangeAPI] {g : Fabric} (hl : Live g) (hb : Cyl.Base g)
    {x} (hx : x ∈ dome) : invWest.Ready (gi g) x := by
  have ha := west_at hl hb hx
  have hi := contDiffAt_toI hx.1
  refine ⟨ha.target, hi.of_le (by decide), ?_, ha.pos, ha.sign,
    ha.eqn.self_of_nhds ▸ ha.source.sliced, ?_⟩
  · exact ((((atlas_cd_w .i).contDiffAt.comp x hi).inv (Real.exp_pos _).ne').of_le (by decide))
  · unfold Change.Positive
    rw [← ha.eqn.self_of_nhds]
    exact ha.positive

variable [Cal.SiteCore] [Cal.SiteData] [Cusp.Engine] [Base] [Layout] [Layout.Suit]
    [Booth] [Keys] [Keys.Index] [Album.Base]
    [Piano] [Fill.Rim] [Fill.Data] [Next.West] [Tracks] [CutD] [FixM] [Next.East] [Door] {e : Cal.Env}
namespace Capture
open SmoothBranching.Extensions
open scoped Ultra.UPar
variable {a : AirRoll e} {p : Hy (Cue e)} (h : Capture e a p)
include h
local notation "act" => actual e p
local notation "s₀" => baseShell e
local notation "sh" => show0 e
local notation "d" => run e p

lemma on_air : Ev ((d).On) := h.fixed.on _ h.disk

lemma passport : Ev (Next.Passport d) :=
  h.passage.passport _ h.disk

lemma cap_room : (sh).cap ∈ Icc 0.193 0.202 :=
  h.cap.symm ▸ (show (0.196 : ℝ) ∈ Icc _ _ by constructor <;> norm_num)

lemma mantle_air : Ev (Ha.Mantle (sh).cap act (d).u (d).v) :=
  h.passport.mono fun hd => h.mantle.plant_mantle
    (by rw [h.cap]; constructor <;> norm_num) hd.pairing.cuff

lemma echo_act : Ev (Echo (s₀).p act) := by
  filter_upwards [h.on_air, h.passport] with i hu hv
  have ht : Cyl.shift (s₀).p = P e := h.period_eq.symm
  refine Ha.echo_plant h.header.echo ?_ ?_ ?_ ?_ <;> rw [ht]
  · exact h.play.period
  · exact h.deck.duet.union.period
  · exact hu.period
  · exact hv.periodic

lemma display_lo : (1000000 : ℕ∞ω) ≤ e.θ.display := by
  exact_mod_cast (show 1000000 ≤ e.θ.display by unfold Turf.display Turf.xt; upar at h.play.valid.tower)

lemma display_pitch : e.θ.display < e.θ.pitch := by
  unfold Turf.display Turf.xt Turf.pitch Turf.sound Turf.cash
  upar at h.play.valid.tower

lemma cd₀u : ContDiff ℝ e.θ.display (sh).u.uncurry :=
  h.base_cd.of_le (by exact_mod_cast (show e.θ.display ≤ depth e by unfold depth Turf.display; omega))

lemma cd₀v : ContDiff ℝ e.θ.display (sh).v.uncurry :=
  iso_cd h.deck.duet.union.iso h.display_pitch

lemma cd_u : Ev (ContDiff ℝ e.θ.display (d).u.uncurry) := by
  filter_upwards [h.on_air] with i hu
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rw [← tx_sp x]
  exact (hu.smooth _ trivial _).of_le
    (by exact_mod_cast (show e.θ.display ≤ e.θ.xt / 10 by unfold Turf.display; omega))

lemma cd_v : Ev (ContDiff ℝ e.θ.display (d).v.uncurry) :=
  h.passport.mono fun h' => iso_cd h'.iso (h.display_pitch.trans_le (Nat.le_add_right ..))

lemma cd_act : Ev (IsCd e.θ.display act) :=
  (h.cd_u.and h.cd_v).mono fun hc => Ha.isCd_plant (WithTop.coe_le_coe.mpr le_top) h.display h.cd₀u h.cd₀v hc.1 hc.2

lemma chamber_vac [Ha.BarrierAPI] : Ev (Ha.VacPair (sh).cap (d).u (d).v) := by
  filter_upwards [h.on_air, h.passport, h.cd_u, h.cd_v,
    h.grace.mute _ h.disk, (h.moon h.disk).armorI, (h.moon h.disk).armorE]
    with i hu hv cu cv hz hi he
  have hk : (d).k = 0 := h.deck.cues.k
  have hc := h.deck.duet.union.cipher
  have fort : Ha.Fort e.θ (sh).setup (sh).east (d).xi (sh).cap (d).u (d).v 1000000 (P e) := {
    cipher := { hc with west := hc.west.of_le le_top, east := hc.east.of_le le_top }
    hallI := ⟨hc.west.of_le le_top,
      ⟨cu.of_le h.display_lo, fun t => hu.per t trivial⟩, hu.period, hu.studio.good, hu.studio.out⟩
    hallE := ⟨{hv.studio with setup := hc.east.of_le le_top},
      ⟨cv.of_le h.display_lo, fun t => hv.per t trivial⟩, hv.periodic⟩
    armorI := hi hz
    armorE := he
    west_eq := by
      intro t x hx
      have h0 := Take.On.zero hu t hx
      rw [Take.F, hk, He.Damp.op_off, add_zero, hu.shrink] at h0
      exact h0
    pair := hv.pairing
    out_zero := hz
  }
  exact (fort.clear le_rfl).2.2

private lemma tends_act {x} (hx : x ∈ X) {n : ℕ∞ω} (hn : n ≤ 1)
    (hu : Ha.Mantle.NeedI x → TendsCAt n uf (fun _ => (d).u.uncurry) (sh).u.uncurry (toI x)) :
    TendsCAt n uf (fun _ => act) (s₀).g x := by
  have hj : n ≤ e.θ.display := hn.trans (le_trans (by decide) h.display_lo)
  conv => arg 4; rw [← Ha.plant_self (g := (s₀).g) (u := (sh).u) (v := (sh).v)]
  exact Ha.tendsCAt_plant (hn.trans (by decide)) hx
    ((h.display.contDiffAt hx).of_le hj).tendsCAt
    (fun _ => (h.cd₀u.of_le hj).contDiffAt.tendsCAt)
    (fun _ => (h.cd₀v.of_le hj).contDiffAt.tendsCAt) hu
    (fun _ => ((h.moon h.disk).raw _ trivial).of_le hn)

lemma tends_zero : TendsCOn 0 uf (fun _ => act) (s₀).g X :=
  fun _ hx => h.tends_act hx (by decide) fun _ => (h.sun h.disk).raw _ trivial

lemma base_act : Ev (Cyl.Base act) :=
  h.header.base.stable_echo h.header.p_pos h.tends_zero h.echo_act

lemma vacuum₀ [SiteBridge] :
    Render.Vac (cut 0.196) (s₀).g :=
  h.good.heart.dwells.vac

lemma vacuum_act [Ha.BarrierAPI] [Ha.CureAPI] : Ev (Render.Vac (cut 0.196) act) := by
  rw [← h.cap]
  have hlo : (2 : ℕ∞ω) ≤ e.θ.display := le_trans (by decide) h.display_lo
  filter_upwards [h.mantle_air, h.base_act, h.cd_act, h.cd_u, h.cd_v, h.chamber_vac]
    with i hm hb hd cu cv hv
  exact (Ha.CureAPI.vac_iff h.cap_room hm hb (hd.of_le hlo) (cu.of_le hlo) (cv.of_le hlo)).mpr hv

attribute [local instance] makeThreats

lemma rho_lt : e.farm.rho < 0.001 := h.legit.farm.rho_lt

lemma smoke_tube {z} (hz : z ∈ smoke e) : rad (sp z) < e.farm.rho :=
  h.layout.safe.tube hz

lemma vertex_tube {z} (hz : z ∈ (Layout.fleet e).vertices) : rad (sp z) < 0.001 :=
  let ⟨i, k, hz⟩ := hz
  (h.smoke_tube (subset_closure ⟨i, k, hz.symm ▸ (Layout.fleet e).event_mem i
    h.layout.safe.full.maxT_pos⟩)).trans h.rho_lt

lemma one_u {z} (hz : rad (sp z) ∈ Ico 0.001 0.5) :
    TendsCAt 1 uf (fun _ => (d).u.uncurry) (sh).u.uncurry z := by
  have enc : ContDiffAt ℝ 1 Reduced.encode (Ha.met (sh).u z) :=
    Reduced.encode_cd contDiffAt_id (Reduced.decode_pos _).ne'
  refine (((h.sun h.disk).one z hz.2 (fun hv => hz.1.not_gt (h.vertex_tube hv))).andThen
    enc.tendsCAt).congr (.of_forall fun _ => Reduced.encode_decode _) ?_
  exact .of_forall fun _ => Reduced.encode_decode _

lemma one_act {x} (hx : x ∈ X) (hr : x ∈ domI → 0.001 ≤ rad (sp (toI x))) :
    TendsCAt 1 uf (fun _ => act) (s₀).g x :=
  h.tends_act hx le_rfl fun hi => h.one_u ⟨hr hi.1, hi.2.trans_lt (by norm_num)⟩

lemma one_ward {x} (hx : x ∈ wardRegion) :
    TendsCAt 1 uf (fun _ => act) (s₀).g x := by
  refine h.one_act (wardRegion_subset hx) ?_
  obtain ⟨z, hz, rfl⟩ := hx
  rw [toI_ofI]
  exact fun _ => le_trans (by norm_num : (0.001 : ℝ) ≤ 0.098) (le_of_lt hz)

lemma one_cap {x} (hx : x ∈ X) (hc : cut 0.196 < lat x) :
    TendsCAt 1 uf (fun _ => act) (s₀).g x := by
  refine h.one_act hx fun hd => le_trans (by norm_num : (0.001 : ℝ) ≤ 0.196) ?_
  exact (le_lat_ofI (radiusAt_half.le.trans (by norm_num))).mp (by rw [ofI_toI hd]; exact hc.le)

lemma w14 : W14 act (s₀).g := W14.of_tends (fun _ => h.one_ward)

open MeasureTheory in
lemma witness [Render.Witness.API] :
    Ev (Render.Witness (cut 0.196) act) := by
  obtain ⟨K, hk, hr, ε, hε, hw⟩ := h.deck.cues.witness.stable h.header.base.good fun x hx =>
    (h.display.contDiffAt hx).of_le (le_trans (by decide) h.display_lo)
  let c := ε / (MeasureTheory.volume.real K + 1)
  have hc : 0 < c := by unfold c; positivity
  have ht : Ev (∀ x ∈ K, ‖act x - (s₀).g x‖ ≤ ε ∧
      ‖‖fderiv ℝ act x - fderiv ℝ (s₀).g x‖ ^ 4‖ ≤ c) := by
    apply hk.eventually_forall_within
    intro x hx
    apply Eventually.filter_mono (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
    have hg := h.one_cap (hr hx).1 (hr hx).2
    have hf := hg.fderiv_right (m := 0) (by decide)
    exact Eventually.and
      ((hg.tendsto.sub (hg.contDiffAt.continuousAt.tendsto.comp tendsto_snd)).norm
        (ge_mem_nhds (by simpa using hε)))
      ((((hf.tendsto.sub (hf.contDiffAt.continuousAt.tendsto.comp tendsto_snd)).norm.pow 4).norm)
        (ge_mem_nhds (by simpa using hc)))
  filter_upwards [ht, h.base_act, h.cd_act] with i ht hb hd
  refine (hw _ hb.good (fun _ hx => (hd.contDiffAt hx).of_le (le_trans (by decide) h.display_lo))
    (fun _ hx => (ht _ hx).1) ?_).mono (le_add_of_nonneg_right hε.le)
  refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
    (fun _ hx => (ht _ hx).2)).trans ?_)
  unfold c
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hε.le)

lemma live₀ : Live (s₀).g :=
  h.header.base.good.live fun _ hx =>
    ((h.display.contDiffAt hx).of_le (le_trans (by decide) h.display_lo)).contDiffWithinAt

lemma live_act : Ev (Live act) :=
  (h.base_act.and h.cd_act).mono fun hb => hb.1.good.live fun _ hx =>
    ((hb.2.contDiffAt hx).of_le (le_trans (by decide) h.display_lo)).contDiffWithinAt

/-! ## Damping

Lite comparisons glue. In the inner dome we change back **from** the
I chamber where Lite convergence is known by the solar estimates. Farther
out, use the first-derivative criterion.
-/

variable [ChangeAPI]

lemma lite_dome : Lite uf (fun _ => met act) (met (s₀).g) dome := by
  have li : Lite uf (fun _ => gi act) (gi (s₀).g) {z | rad (sp z) < 0.133} := by
    have hh := (h.sun h.disk).lite
    refine hh.congr_local (fun _ hx => (h.mantle.i _ (show rad _ ≤ (0.133 : ℝ) from le_of_lt hx)).symm) fun x hx => ?_
    filter_upwards [tendsto_fst.eventually h.mantle_air,
      tendsto_snd.eventually (hh.op.eventually_mem hx)] with i hm hz
    exact (hm.i _ (show rad _ ≤ (0.133 : ℝ) from le_of_lt hz)).symm
  have hr : ∀ x ∈ dome, invWest.Ready (gi (s₀).g) x :=
    fun _ => west_ready h.live₀ h.header.base
  refine (li.changeLite (C := invWest) open_dome (fun _ hx => hx.2) hr (fun _ hx => (hr _ hx).fixed)).congr_local
    (fun _ hx => (west_at h.live₀ h.header.base hx).eqn.self_of_nhds.symm) fun x hx => ?_
  filter_upwards [tendsto_fst.eventually h.live_act, tendsto_fst.eventually h.base_act,
    tendsto_snd.eventually (open_dome.eventually_mem hx)] with i hl hb hx
  exact (west_at hl hb hx).eqn.self_of_nhds.symm

lemma lite_act : Lite uf (fun _ => met act) (met (s₀).g) X := by
  refine Lite.of_local isOpen_X fun x hx => ?_
  by_cases hx' : x ∈ dome
  · exact ⟨_, hx', h.lite_dome⟩
  let U := {x ∈ X | cut 0.127 < lat x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hz =>
    (isOpen_X.eventually_mem hz.1).and
      ((contDiffAt_lat (k:=0) hz.1).continuousAt (lt_mem_nhds hz.2))
  have ht : TendsCOn 1 uf (fun _ => met act) (met (s₀).g) U := by
    refine tendsCOn_met fun z hz => h.one_act hz.1 fun hd =>
      le_trans (by norm_num : (0.001 : ℝ) ≤ 0.127) ?_
    exact (le_lat_ofI (radiusAt_half.le.trans (by norm_num))).mp (by rw [ofI_toI hd]; exact hz.2.le)
  refine ⟨U, ⟨hx, lt_of_not_ge fun hh => hx' (mem_dome hx hh)⟩,
    lite_of_tends ⟨ho, fun _ hz => h.live₀ _ hz.1, ?_, ht.of_le (by decide)⟩ ht⟩
  intro z hz
  filter_upwards [tendsto_fst.eventually h.live_act, tendsto_snd.eventually (ho.eventually_mem hz)]
    with i hl hz using hl _ hz.1

lemma ma_act [HeaderWorld] [Damping.TransferAPI] :
    Ev (Damping.Ma (1.01 / e.θ.S) act) :=
  Damping.TransferAPI.ma_lite h.header.ma h.header.p_pos h.header.echo h.echo_act h.lite_act

open Geometry in
lemma lite_i : ∃ U, shell 0 Geometry.Sector.R ⊆ U ∧ Lite uf (fun _ => gi act) (s₀).i U :=
  ⟨_, fun _ hx => h.header.base.face_i (hx.2.trans (by norm_num [Geometry.Sector.R])),
    lite_back h.lite_act .i⟩

end Capture

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics
