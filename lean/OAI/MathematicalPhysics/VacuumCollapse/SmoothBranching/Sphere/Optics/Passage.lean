module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.OpticsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# Through the neck

Using fixed-surface comparisons before rechart:

* The pin test follows from a probe-transfer variant.
* We prepare the launch data for neck crossing. `Pass` records
  what we need from the wall tests. Prove them at arbitrarily small
  standard tolerance using exits at a fixed gate, then saturate; get
  a good wall for the prescribed metric, close to the double. This
  is `Mission.Crossing`. Obtain secant control too (wall data:
  `angle`, normalized angular momentum `bag`, `stamp`).
* In `Bridge` and `LitHall` we show the neck region between the
  wall and target latitude caps, away from the pole caps, is
  prepared for the Lyapunov argument and has rising clock.
* Finish with Lyapunov control on individual rays and ray secants,
  using a variable log-clock. A lower separation bound gives both
  injectivity and non-refocusing.

Provides the optics API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Real Ultra Cyl Geometry Steer Bichar
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Tools for fixed gates -/

lemma gate_radial {g : Fabric} {r : ℝ} (hg : Cyl.Base g) (hl : Live g)
    (hr : 0.145 < r) (ht : Geometry.Radial (ge g) r) : Sector.Gate r g := by
  refine ⟨by linarith, hl, fun z hz he => ?_⟩
  have hm := mem_domI_of_lat hz (he.trans_lt (cut_lt_one (by linarith)))
  rw [← ofE_toE hm] at he ⊢
  have hu := radiusAt_half.trans (show _ < r by linarith)
  have hb := le_antisymm ((lat_ofE_le hu.le).mp he.le) ((le_lat_ofE hu.le).mp he.ge)
  rw [rising_lat_iff (hu.trans_eq hb.symm), rising_rad (rad_pos_iff.mp (by linarith)),
    Rechart.rear_face hg.good (hr.trans_eq hb.symm)]
  exact ht _ hb

lemma plus_fabric {g : Hy Fabric} {g₀ : Fabric}
    (hg : Ev (Live g)) (hb : Live g₀) (ht : TendsCOn 2 uf @g g₀ X) :
    Plus uf (fun _ => met g) (fun _ => Corr.unit) (met g₀) X := by
  have hf : TendsCOn 2 uf (fun _ => met g) (met g₀) X :=
    fun z hz => (ht z hz).post EAlg.mat.contDiff.contDiffAt
  refine plus_of_tends ⟨isOpen_X, hb, ?_, fun z hz => (hf z hz).of_le bot_le⟩ hf
  intro z hz
  filter_upwards [tendsto_fst.eventually hg,
    tendsto_snd.eventually (isOpen_X.mem_nhds hz)] with p hp hp'
  exact hp _ hp'

/-! ## Pin

Physical comparison is available in the pre-rechart coordinates.
Label control in I uses the arena in post-rechart coordinates, compatible
up to radius 0.145. Thus the probe arguments apply directly there by
`Agrees`, and rechart covariance concludes.
-/

section

open Geometry.Sector.Proof

lemma nearr {s : Hy ℝ} (hs : Near (𝓝[>] 0) s)
    {r : ℝ} (hr : r ∈ Icc 0.15 0.204) :
    Near (𝓝 0.17) ((Rechart.neck s).r r) := by
  have h := (hs.tendsto.mono_right nhdsWithin_le_nhds).mul_const (r - 0.17)
  have h' := h.const_add 0.17
  rw [zero_mul, add_zero] at h'
  apply h'.congr'
  filter_upwards [hs.mem (Ioo_mem_nhdsGT zero_lt_one)] with i hi
  exact (Rechart.neck_r hi hr).symm

lemma zlimit {s : Hy ℝ} (hs : Near (𝓝[>] 0) s) (δ : ℝ) :
    ZLimit ((Rechart.neck s).space '' Neck.locus δ) {x | rad x = 0.17} := by
  intro z y hy hn hz
  have hr : Near (𝓝 0.17) (rad (sp (toI z))) := by
    have hb : Ev (rad (sp (toI z)) ∈
        Icc ((Rechart.neck s).r 0.169) ((Rechart.neck s).r 0.171)) := by
      filter_upwards [hz] with _ hi
      obtain ⟨x, hx, he⟩ := hi.2
      rw [← he, Rechart.rad_space]
      exact (Rechart.neck s).strictMono_r.monotone.mapsTo_Icc (Neck.locus_radius hx)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (nearr hs (by norm_num)).tendsto (nearr hs (by norm_num)).tendsto
      (hb.mono fun h => h.1) (hb.mono fun h => h.2)
  have hm : y ∈ domI := by
    refine (Sector.limit_tube (rho := 1) hy hn ?_).1
    filter_upwards [hz, hr.mem (Iic_mem_nhds (show (0.17 : ℝ) < 1 by norm_num))]
      with _ hi hi' using ⟨hi.1, hi'⟩
  exact ⟨hm, tendsto_nhds_unique
    (((hn.map (contDiffAt_toI hm).continuousAt).map continuous_sp.continuousAt).map
      continuous_rad.continuousAt).tendsto hr.tendsto⟩

lemma finish_pin [ChangeAPI] {rho δ : ℝ} {g : Fabric} {h : Sheet} (R : Rechart)
    (hr : rho < 0.001) (hc : R.r 0.203 ∈ Ioo 0.145 0.195)
    (hg : Cyl.Base g) (hl : Live g) (hd : IsCd 2 g) (hb : Cyl.Base (R.fabric g))
    (hp : Sector.Pin rho (R.space '' Neck.locus δ) 0.195 g h (gi (R.fabric g))) :
    Sector.Pin rho (Neck.locus δ) 0.203 (R.fabric g) h (gi (R.fabric g)) := by
  have ha : Sector.Gate (R.r 0.203) g := by
    refine gate_radial hg hl hc.1 ((R.radial ..).mp fun z hz => ?_)
    rw [← Rechart.rear_face hb.good (by rw [hz]; norm_num)]
    exact hb.rear z (by rw [hz]; norm_num)
  apply R.pin hg.good hd (by linarith) (by norm_num) (mapsTo_image ..)
  apply hp.shrink ha hc.2.le
  apply Sector.zone_before ha.large
  rintro _ ⟨x, hx, rfl⟩
  rw [Rechart.rad_space]
  exact R.strictMono_r ((Neck.locus_radius hx).2.trans_lt (by norm_num))

variable [Sheet.ArenaWindowAPI] [Sheet.GentleTransferAPI] [Sheet.BasinAPI]
  [Sheet.LabelAPI] [ChangeAPI] [LensAPI]

theorem rear_pin {rho : ℝ} {s : Hy ℝ} {g b : Hy Fabric} {h : Hy Sheet}
    {g₀ : Fabric} {h₀ : Sheet} (δ : ℝ)
    (hr : rho < 0.001)
    (hs : Near (𝓝[>] 0) s)
    (hf : TendsCOn 3 uf @g g₀ X)
    (ht : Ev (b = (Rechart.neck s).fabric g ∧ Cyl.Base g ∧ Echo 1 g ∧ IsCd 2 g ∧
      Cyl.Base b ∧ Sector.AboveTube h ∧
      ∃ ξ, h.Arena (gi b) (Cyl.shift 1) Sector.R ξ))
    (hw : Sheet.ArenaWindow Sector.R h (gi b) Bichar.Corr.unit 0 h₀ (gi g₀))
    (hb : Cyl.Base g₀)
    (hp : Sector.Pin rho {x | rad x = 0.17} 0.195 g₀ h₀ (gi g₀)) :
  Ev (Sector.Pin rho (Neck.locus δ) 0.203 b h (gi b)) := by
  have hl : Ev (Live g) := ht.mono fun hh =>
    hh.2.1.good.live fun _ hx => (hh.2.2.2.1.contDiffAt hx).contDiffWithinAt
  have hf' : TendsCOn 2 uf @g g₀ X := fun z hz => (hf z hz).of_le (by decide)
  have hl₀ : Live g₀ := hb.good.live fun z hz => (hf' z hz).contDiffAt.contDiffWithinAt
  have hcap : (0.195 : ℝ) ∈ Icc 0.182 0.203 := by norm_num
  have hm : Sector.Match 0.195 g Corr.unit g₀ :=
    ⟨hb.gate hl₀ hcap, X, Sector.stage_subset, (plus_fabric hl hl₀ hf').toWeak⟩
  have he := ht.mono fun hh => hh.2.2.1
  have hp' := pin_fixed hr (zlimit hs δ) Nat.zero_lt_one ?_ he ?_ ?_ hm hb hw hp
  · have hc := (nearr hs (r := 0.203) (by norm_num)).mem
      (Ioo_mem_nhds (a := 0.145) (b := 0.195) (by norm_num) (by norm_num))
    filter_upwards [ht, hl, hc, hp'] with _ hh hl' hc' hpin
    obtain ⟨heq, hh⟩ := hh
    rw [heq] at hh hpin ⊢
    exact finish_pin _ hr hc' hh.1 hl' hh.2.2.1 hh.2.2.2.1 hpin
  · filter_upwards [ht, hl] with _ hh hl'
    exact ⟨hh.2.1.gate hl' hcap, hh.2.1, hh.2.2.2.2.2.1, Sector.linked_unit⟩
  · filter_upwards [ht] with _ hh
    rw [hh.1]
    intro z hz
    have hu : rad (sp z) < 0.145 := hz.2.trans_lt (by norm_num)
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt (Iio_mem_nhds hu)]
      with y hy using (Rechart.gi_fabric _ _ hy).symm
  · refine ht.mono fun hh => ?_
    obtain ⟨ξ, ha⟩ := hh.2.2.2.2.2.2
    exact ⟨ξ, ha, rfl⟩

end

/-! ## Launch notation -/

def apex (x : V 3) := ofI (tx 0 x)
def start (x : V 3) : ℝ := apex x 0
def shot (x p : V 3) : Phase := (sp (apex x), p)

def Scout (rho b : ℝ) (g : Fabric) : Prop :=
  Sector.Cone rho (fun _ _ => 0) ∅ b g

lemma allowed_any {x p : V 3} {rho} (hx : rad x ≤ rho) (hp : p ≠ 0) :
    Sector.Allowed rho (fun _ _ => 0) (start x) (shot x p) := by
  refine ⟨?_, hp, le_rfl⟩
  change tx _ (sp (apex x)) ∈ _
  rw [start, tx_sp]
  exact ⟨ofI_mem _, by simpa [apex]⟩

lemma un_ne {p : V 3} (hp : rad p = 1) : p ≠ 0 := rad_pos_iff.mp (by simp [hp])

lemma Scout.exit {rho b : ℝ} {g : Fabric} (h : Scout rho b g)
    {x p : V 3} (hx : rad x ≤ rho) (hp : p ≠ 0) :
    Sector.Exit g b (start x) (shot x p) :=
  Sector.Cone.exit h (allowed_any hx hp)

lemma inBelt_cut {r : ℝ} (hr : r ∈ belt) {z : V 4} (hz : z ∈ X)
    (he : lat z = cut r) :
    InBelt z ∧ radius z = r := by
  have hm := mem_domI_of_lat hz (he.trans_lt (cut_lt_one (belt_pos hr)))
  rw [← ofE_toE hm] at he
  have hu := radiusAt_half.le.trans (le_trans (by norm_num) hr.1.le)
  have hb : radius z = r :=
    le_antisymm ((lat_ofE_le hu).mp he.le) ((le_lat_ofE hu).mp he.ge)
  exact ⟨⟨hm, hb.symm ▸ hr⟩, hb⟩

namespace Dial
variable (d : Dial)

def state (x p : V 3) := ray (met d.g) (start x) (shot x p)

def pointAt (x p : V 3) (t : ℝ) := tx t (d.state x p t).1
def mom (x p : V 3) (t : ℝ) := (d.state x p t).2

def hit (b : ℝ) (x p : V 3) := Sector.landing d.g b (start x) (shot x p)

def z (b : ℝ) (x p : V 3) := d.pointAt x p (d.hit b x p)
def u (b : ℝ) (x p : V 3) := d.mom x p (d.hit b x p)
def ν (b : ℝ) (x p : V 3) := d.energy (d.z b x p) (d.u b x p)
def angle (b : ℝ) (x p : V 3) := aim (d.z b x p)
def stamp (b : ℝ) (x p : V 3) := d.clock (d.z b x p)
def bag (b : ℝ) (x p : V 3) :=
  (d.r (d.z b x p) / d.ν b x p) • d.cargo (d.z b x p) (d.u b x p)

def adjust := rear d.C d.b.S d.b.l
def cap := d.adjust.r 0.203
def rim := d.adjust.r 0.204

structure TestAt (ok : Sector.Rule) (γ b ε : ℝ) (x p : V 3) : Prop where
  energy_pos : 0 < d.ν b x p
  diff : DifferentiableAt ℝ (d.angle b x) p
  diff_bag : DifferentiableAt ℝ (d.bag b x) p
  diff_stamp : DifferentiableAt ℝ (d.stamp b x) p
  aim : ‖d.angle b x p + p‖ < 0.0001
  aim_deriv : ‖fderiv ℝ (d.angle b x + dir) p‖ < 0.0001
  light : ‖d.bag b x p‖ < ε
  light_deriv : ‖fderiv ℝ (d.bag b x) p‖ < ε
  flat : ‖fderiv ℝ (d.stamp b x) p‖ < ε
  clear : 0 ≤ ok x (-p) → Outside (8 * γ) (d.angle b x p)

structure Pass (rho : ℝ) (ok : Sector.Rule) (γ b ε : ℝ) : Prop where
  pos : 0 < ε
  level : b ∈ Ioo 0.162 0.17
  before : b < d.adjust.r 0.169
  gap : 0.17 - b < ε
  gate : Sector.Gate b d.g
  scout : Scout rho b d.g
  test : ∀ x, rad x ≤ rho → ∀ p, rad p = 1 → d.TestAt ok γ b ε x p

end Dial

/-! ## Limits at fixed wall thickness -/

namespace Mission
variable (m : Mission)

def initial : Dial :=
  ⟨m.n, m.C, ⟨m.S, 0, fun _ => m.S.g, fun _ _ => (0, 0, 0)⟩, m.w₀⟩

lemma double : Double m.S := m.focus.double₀

lemma base_d : Ev (Cyl.Base m.d.g) := m.focus.base m.mem

lemma setup : Ev m.d.SetUp := by
  filter_upwards [m.focus.double, m.focus.station m.mem, m.focus.positive, m.focus.live m.mem]
    with _ hd hs hp hl using ⟨fun ht => m.offset_cd ht, hd, hs, hp, hl⟩

lemma shoulders : Ev (Shoulders m.d.b.S m.d.g m.d.b.l m.K) :=
  m.focus.shoulders m.mem m.ample

lemma C_large : 100 ≤ m.C := by linarith [m.ample.1, m.large]

lemma ratio_mem : Ev (ratio m.C m.d.b.S m.d.b.l ∈ Ioo 0 1) :=
  m.focus.ratio_mem (by linarith [m.C_large])

lemma adjust {r : ℝ} (hr : r ∈ Icc 0.15 0.204) : Near (𝓝 0.17) (m.d.adjust.r r) :=
  nearr (Near.within (m.focus.ratio_near m.C) (m.ratio_mem.mono fun h => h.1)) hr

lemma x_near {r : Hy ℝ} {r₀} (hn : Near (𝓝 r₀) r) :
    Near (𝓝 ((meterE m.S).toX r₀)) (m.d.meter.toX r) :=
  tendsto_const_nhds.add (m.focus.gain.tendsto.mul (hn.tendsto.sub_const _))

lemma plus : Plus uf (fun _ => met m.d.g) (fun _ => Corr.unit) (met m.S.g) X :=
  plus_fabric (m.focus.live m.mem) m.double.live
    fun z hz => (m.focus.tends m.mem z hz).of_le (by exact_mod_cast (show 2 ≤ m.J + 8 by omega))

lemma tends_r {y : V 4} (hy : InBelt y) :
    TendsCAt 1 uf (fun _ => m.d.r) m.initial.r y := by
  have hr := (hy.radius_cd.of_le (by decide : (1 : ℕ∞ω) ≤ ∞))
  have ho := (((m.offset_cd hy.aim_unit).comp y hy.aim_cd).of_le
    (by decide : (1 : ℕ∞ω) ≤ ∞))
  exact (tendsCAt_fixed.add ((tendsCAt_const m.focus.gain.tendsto).mul
    (hr.tendsCAt.sub tendsCAt_fixed))).add
    ((tendsCAt_const (m.focus.tiny.tendsto.pow 2)).mul (tendsCAt_fixed.add ho.tendsCAt))

lemma cd_cross (k : ℕ∞ω) :
    ContDiff ℝ k (fun z : V 3 × V 3 => crossProduct z.1 z.2) := by
  let c : V 3 →L[ℝ] V 3 →L[ℝ] V 3 := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct)
  exact (c.contDiff.comp contDiff_fst).clm_apply contDiff_snd

lemma tends_cargo {y : V 4} (hy : InBelt y) (p : V 3) :
    TendsCAt 1 uf (fun _ => Function.uncurry m.d.cargo) (Function.uncurry m.initial.cargo)
      (y, p) := by
  have hx : ContDiff ℝ 1 (fun z : V 4 × V 3 => crossProduct (sp z.1) z.2) :=
    (cd_cross _).comp (contDiff_fst.sp.prodMk contDiff_snd)
  have hd : ContDiffAt ℝ 1 (fun z : V 4 × V 3 => z.2 ⬝ᵥ sp z.1) (y, p) :=
    (contDiff_snd.dotProduct contDiff_fst.sp).contDiffAt
  have hry : radius y ≠ 0 := hy.pos.ne'
  have h₁ : ContDiffAt ℝ 1 (fun z => 99 / radius z) y :=
    contDiffAt_const.div (hy.radius_cd.of_le (by decide)) hry
  have hr := h₁.comp (y, p) contDiffAt_fst
  exact hx.contDiffAt.tendsCAt.prodMk (hd.tendsCAt.mul (hr.tendsCAt.mul
    (tendsCAt_const ((m.focus.tiny.tendsto.pow 2).div m.focus.gain.tendsto m.double.gain_neg.ne))))

lemma tends_energy {y : V 4} (hy : y ∈ X) {p : V 3} (hp : p ≠ 0) :
    TendsCAt 1 uf (fun _ => Function.uncurry m.d.energy) (Function.uncurry m.initial.energy)
      (y, p) := by
  have hi : TendsCAt 1 uf (fun _ => id) id (y, p) := tendsCAt_id
  have hg : TendsCAt 1 uf (fun _ => met m.d.g) (met m.S.g) y :=
    ((m.focus.tends m.mem y hy).of_le
      (by exact_mod_cast (show 1 ≤ m.J + 8 by omega))).post EAlg.mat.contDiff.contDiffAt
  have hw := ((hi.fst.andThen hg).prodMk hi.snd).post (cd_wav (m.double.base.good y hy) hp)
  exact ((hw.prodMk hi.fst).post (contDiff_fst.dotProduct contDiff_snd).contDiffAt).neg

def weight (b : ℝ) := (meterE m.S).toX b

lemma weight_eq (b : ℝ) : m.weight b = (35 * m.S.b) * (0.17 - b) := by
  simp only [weight, Meter.toX, meterE]; ring

structure Window (b : ℝ) : Prop where
  level : b ∈ Ioo 0.162 0.17
  scout : Scout m.rho b m.S.g

namespace Window

variable {m} {b : ℝ} (w : m.Window b)
include w

lemma belt : b ∈ belt := Ioo_subset_Ioo (by norm_num) (by norm_num) w.level

lemma high : 0.145 < b := lt_trans (by norm_num) w.level.1

lemma positive : 0 < m.weight b := by
  rw [weight_eq]
  exact mul_pos (mul_pos (by norm_num) m.double.dry.b_pos) (sub_pos.mpr w.level.2)

lemma gate₀ : Sector.Gate b m.S.g := by
  refine gate_radial m.double.base m.double.live w.high fun z hz => ?_
  rw [radialAt_iff (rad_pos_iff.mp (hz.symm ▸ belt_pos w.belt))]
  obtain ⟨he, _, hd⟩ := m.double
  have hb : b ∈ Icc 0.111 0.211 :=
    Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self w.level)
  exact hd.temporal_e_double he (by rwa [hz]) (by rw [hz]; exact w.level.2.ne)

lemma gate : Ev (Sector.Gate b m.d.g) := by
  have h := (m.focus.tiny.tendsto.pow 2).const_mul m.K
  have h' := (m.x_near (.const b)).tendsto.abs
  have hlt := h.eventually_lt h' (by simpa [weight] using abs_pos_of_pos w.positive)
  filter_upwards [m.shoulders, m.setup, m.base_d, hlt] with _ hs hd hb hle
  exact gate_radial hb hd.live w.high (hs b
    (Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self w.level)) hle.le)

lemma scout_d [LensAPI] : Ev (Scout m.rho b m.d.g) := by
  have hm : Sector.Match b m.d.g Corr.unit m.S.g :=
    ⟨w.gate₀, X, Sector.stage_subset, m.plus.toWeak⟩
  exact Sector.Proof.transfer_cone_fixed m.base.small continuous_const isCompact_empty
    (by decide : 0 < 1) (ev_and.mpr ⟨w.gate, m.focus.echo m.mem⟩) hm w.scout

end Window

structure Site (b ε : ℝ) (x : V 3) (A J : V 3 → V 3) : Prop extends m.Window b where
  vertex : rad x ≤ m.rho
  test : WallTest m.ok (8 * m.γ) m.S.g b ε x A J

namespace Site
variable {m} {b ε : ℝ} {x p : V 3} {A J : V 3 → V 3} (a : m.Site b ε x A J)
  (hp : p ≠ 0)
include a hp

lemma exit : Sector.Exit m.initial.g b (start x) (shot x p) :=
  a.scout.exit a.vertex hp

lemma through : Through (met m.initial.g) X (start x) (shot x p) (m.initial.hit b x p) :=
  (a.exit hp).spec.2.1.mono Sector.stage_subset

lemma pos : InBelt (m.initial.z b x p) ∧ radius (m.initial.z b x p) = b :=
  inBelt_cut a.toWindow.belt (a.through hp).finish (a.exit hp).spec.2.2

lemma gain : m.initial.r (m.initial.z b x p) = m.weight b := by
  rw [Dial.r, (a.pos hp).2, show m.initial.b.l = 0 by rfl, zero_pow (by decide), zero_mul, add_zero]
  rfl

lemma read :
    0 < m.initial.ν b x p ∧ m.initial.angle b x p = A p ∧
    crossProduct (sp (m.initial.z b x p)) (m.initial.u b x p) = m.initial.ν b x p • J p := by
  have hs := (a.exit hp).spec
  obtain ⟨hn, ha, hj⟩ := a.test.hit _ hp _ hs.1 hs.2.1 hs.2.2
  simp only [Dial.angle, Dial.z, Dial.pointAt, aim, sp_tx]
  exact ⟨hn, ha.symm, hj⟩

lemma load : m.initial.bag b x p = m.weight b • (J p, 0) := by
  have hn := (a.read hp).1
  rw [Dial.bag, a.gain hp, Dial.cargo, (a.read hp).2.2, show m.initial.b.l = 0 by rfl]
  simp [smul_smul, hn.ne']

variable {y : Hy (V 3)} (ny : Near (𝓝 x) y)
include ny

lemma z_u :
    TendsCAt 1 uf (fun _ => m.d.z b y) (m.initial.z b x) p ∧
    TendsCAt 1 uf (fun _ => m.d.u b y) (m.initial.u b x) p := by
  have na : Near (𝓝 (apex x)) (apex y) :=
    ((Near.const 0).prodMk ny).map
      (contDiff_ofI.continuous.comp (txCLE 3).continuous).continuousAt
  have hf : TendsCAt 1 uf (fun _ p => (start y, shot y p))
      (fun p => (start x, shot x p)) p :=
    (tendsCAt_const (na.map (continuous_apply 0).continuousAt).tendsto).prodMk
      ((tendsCAt_const (na.map continuous_sp.continuousAt).tendsto).prodMk tendsCAt_id)
  have ht := hf.andThen (Sector.tends_landing a.toWindow.gate a.toWindow.gate₀ m.plus
    (a.exit hp))
  have hr := (hf.fst.prodMk (hf.snd.prodMk ht)).andThen
    (m.plus.full _ (a.through hp))
  exact ⟨(ht.prodMk hr.fst).post (txCLE 3).contDiff.contDiffAt, hr.snd⟩

lemma ν :
    TendsCAt 1 uf (fun _ => m.d.ν b y) (m.initial.ν b x) p :=
  let h := a.z_u hp ny
  (h.1.prodMk h.2).andThen (m.tends_energy (a.through hp).finish
    (a.through hp).lives.finish.2)

lemma angle : TendsCAt 1 uf (fun _ => m.d.angle b y) A p := by
  refine ((a.z_u hp ny).1.post ((a.pos hp).1.aim_cd.of_le (by decide))).congr
    (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_ne_nhds hp] with q hq using (a.read hq).2.1

lemma bag :
    TendsCAt 1 uf (fun _ => m.d.bag b y) (fun p => m.weight b • (J p, 0)) p := by
  obtain ⟨hz, hu⟩ := a.z_u hp ny
  have hr := hz.andThen (m.tends_r (a.pos hp).1)
  have hc := (hz.prodMk hu).andThen (m.tends_cargo (a.pos hp).1 _)
  refine ((hr.div (a.ν hp ny) (a.read hp).1.ne').smul hc).congr
    (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_ne_nhds hp] with q hq using a.load hq

lemma stamp :
    TendsCAt 1 uf (fun _ => m.d.stamp b y) (fun _ => -log (m.weight b)) p := by
  have h := (a.z_u hp ny).1.andThen (m.tends_r (a.pos hp).1)
  refine (h.post (contDiffAt_log.mpr ?_)).neg.congr (Eventually.of_forall fun _ => rfl) ?_
  · rw [a.gain hp]
    exact a.toWindow.positive.ne'
  · filter_upwards [eventually_ne_nhds hp] with q hq using congrArg (-log ·) (a.gain hq)

variable {η : ℝ}
omit hp ny

lemma light (hp : rad p = 1) (he : (35 * m.S.b) * ε < η) :
    ‖m.weight b • (J p, (0 : ℝ))‖ < η ∧
    ‖fderiv ℝ (fun p => m.weight b • (J p, (0 : ℝ))) p‖ < η := by
  let L := fderiv ℝ J p
  have hJ := (a.test.diff p (un_ne hp)).2.hasFDerivAt
  have hw := a.toWindow.positive
  have hh : m.weight b * (‖J p‖ + ‖L‖) < η := by
    rw [weight_eq, mul_assoc]
    exact (mul_lt_mul_of_pos_left (a.test.impulse p hp)
      (mul_pos (by norm_num) m.double.dry.b_pos)).trans he
  constructor
  · rw [norm_smul, Real.norm_of_nonneg hw.le]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by simp) hw.le) hh
  change ‖fderiv ℝ (m.weight b • fun p => (J p, (0 : ℝ))) p‖ < η
  rw [((hJ.prodMk (hasFDerivAt_const (c := (0 : ℝ)) ..)).const_smul (m.weight b)).fderiv,
    norm_smul, Real.norm_of_nonneg hw.le]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))) hw.le) hh
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
    simpa using L.le_opNorm v

variable {q : Hy (V 3)} (nq : Near (𝓝 p) q)

omit a
include nq
section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Hy (V 3 → F)} {f₀ : V 3 → F} (hf : TendsCAt 1 uf @f f₀ p)
include hf

lemma diff : Ev (DifferentiableAt ℝ f q) := by
  filter_upwards [(tendsto_id.prodMk nq.tendsto).eventually
    (hf.eventually_contDiffAt le_rfl (by decide))] with _ h
  exact h.differentiableAt one_ne_zero

lemma slope (h : ‖fderiv ℝ f₀ p‖ < η) : Ev (‖fderiv ℝ f q‖ < η) :=
  ((hf.tendsto_fderiv le_rfl).comp (tendsto_id.prodMk nq.tendsto)).norm.eventually
    (gt_mem_nhds h)

end

include a ny

lemma clear (hp : rad p = 1) :
    Ev (0 ≤ m.ok y (-q) → Outside (8 * m.γ) (m.d.angle b y q)) := by
  refine ev_imp.mpr fun ht => ?_
  have hc := ((ny.prodMk nq.neg).map m.base.cont.continuousAt).closed isClosed_Ici ht
  exact ((a.angle (un_ne hp) ny).near nq).mem
    ((outside_open _).mem_nhds (a.test.clearance _ hp hc))

lemma pass (hp : rad p = 1) (he : (35 * m.S.b) * ε < η) (hη : 0 < η) :
    Ev (m.d.TestAt m.ok m.γ b η y q) := by
  have hn := un_ne hp
  have hA := a.angle hn ny
  have hB := a.bag hn ny
  have hS := a.stamp hn ny
  obtain ⟨hB₀, hB₁⟩ := a.light hp he
  obtain ⟨hA₀, hA₁⟩ := a.test.aim _ hp
  filter_upwards [((a.ν hn ny).near nq).mem (Ioi_mem_nhds (a.read hn).1),
    diff nq hA, diff nq hB, diff nq hS,
    ((hA.near nq).add nq).norm.mem (Iio_mem_nhds hA₀),
    slope nq (hA.add (contDiffAt_dir hn).tendsCAt) hA₁,
    (hB.near nq).norm.mem (Iio_mem_nhds hB₀), slope nq hB hB₁,
    slope nq hS (η := η) (by simpa using hη), a.clear ny nq hp]
    with _ hn h1 h2 h3 hA hA' hB hB' hS' hc
  exact ⟨hn, h1, h2, h3, hA, hA', hB, hB', hS', hc⟩

end Site

lemma pass_std [LensAPI] {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, Ev (m.d.Pass m.rho m.ok m.γ b η) := by
  have hbpos := mul_pos (by norm_num : (0 : ℝ) < 35) m.double.dry.b_pos
  obtain ⟨ε, he, he'⟩ := exists_between (lt_min hη (div_pos hη hbpos))
  obtain ⟨b, hb, hb', hc, ht⟩ := m.wall ε he
  have w : m.Window b := ⟨hb, hc⟩
  have hall : Ev (∀ x, rad x ≤ m.rho → ∀ p, rad p = 1 → m.d.TestAt m.ok m.γ b η x p) := by
    simp only [ev_forall, ev_imp]
    intro y hy q hq
    obtain ⟨x, hx, ny⟩ := (isCompact_rad_le _).exists_near hy
    obtain ⟨p, hp, nq⟩ := (isCompact_rad_eq _).exists_near hq
    obtain ⟨A, J, ht'⟩ := ht x hx
    exact Site.pass ⟨w, hx, ht'⟩ ny nq hp ((lt_div_iff₀' hbpos).mp (lt_min_iff.mp he').2) hη
  refine ⟨b, ?_⟩
  have hn := m.adjust (r := 0.169) (by norm_num)
  filter_upwards [w.gate, w.scout_d, hall, hn.mem (Ioi_mem_nhds hb.2)] with _ hg hs ht hb''
  exact ⟨hη, hb, hb'', hb'.trans (lt_min_iff.mp he').1, hg, hs, ht⟩

structure Crossing where
  level : Hy ℝ
  ε : Hy ℝ
  tiny : Near (𝓝 0) ε
  pass : Ev (m.d.Pass m.rho m.ok m.γ level ε)

theorem crossing [LensAPI] : Nonempty m.Crossing := by
  obtain ⟨N, hN, h⟩ := overspill (fun n =>
    ∃ b, m.d.Pass m.rho m.ok m.γ b (1 / (n + 1 : ℝ))) fun n => by
      obtain ⟨b, hb⟩ := m.pass_std (η := 1 / (n+1 : ℝ)) (by positivity)
      exact ev_exists.mpr ⟨_, hb⟩
  obtain ⟨b, hb⟩ := ev_exists.mp h
  exact ⟨⟨b, _, hN.map tendsto_one_div_add_atTop_nhds_zero_nat, hb⟩⟩

end Mission

/-! ## Secants of wall data -/

section

variable {p q : V 3}

lemma rad_two (p : V 3) : rad p ≤ 2 * ‖p‖ :=
  (rad_le p).trans (mul_le_mul_of_nonneg_right (by rw [sqrt_le_iff]; norm_num) (norm_nonneg _))

lemma norm_dir (hp : 0.5 ≤ rad p) : ‖fderiv ℝ dir p‖ ≤ 6 := by
  have hp' : 0 < rad p := by linarith
  have hn := rad_pos_iff.mp hp'
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  have hv : ‖(dir p ⬝ᵥ v) • dir p‖ ≤ 2 * ‖v‖ := by
    refine (norm_le_rad _).trans ?_
    rw [rad_smul, rad_dir hn, mul_one]
    exact (abs_dotProduct_le _ _).trans (by rw [rad_dir hn, one_mul]; exact rad_two v)
  rw [fderiv_dir hn, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp'.le)]
  calc
    _ ≤ 2 * (‖v‖ + 2 * ‖v‖) := mul_le_mul
      (by rw [inv_eq_one_div, div_le_iff₀ hp']; linarith)
      ((norm_sub_le ..).trans (add_le_add le_rfl hv)) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

lemma on_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V 3 → E) {K : ℝ} (hk : 0 ≤ K)
    (hf : ∀ r : V 3, rad r = 1 → DifferentiableAt ℝ f r ∧ ‖fderiv ℝ f r‖ ≤ K)
    (hp : rad p = 1) (hq : rad q = 1) (hc : ‖q - p‖ ≤ 0.25) :
    ‖f q - f p‖ ≤ K * 6 * ‖q - p‖ := by
  have h (r) (hr : r ∈ Metric.closedBall p 0.25) :
      DifferentiableAt ℝ (f ∘ dir) r ∧ ‖fderiv ℝ (f ∘ dir) r‖ ≤ K * 6 := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hr
    have hl : 0.5 ≤ rad r := by linarith [rad_two (p - r), rad_sub_rad_le p r]
    have hn : r ≠ 0 := rad_pos_iff.mp (by linarith)
    obtain ⟨hd, hb⟩ := hf _ (rad_dir hn)
    have hi := differentiableAt_dir hn
    rw [fderiv_comp _ hd hi]
    exact ⟨hd.comp _ hi, (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul hb (norm_dir hl) (norm_nonneg _) hk)⟩
  have hm := (convex_closedBall p 0.25).norm_image_sub_le_of_norm_fderiv_le
    (fun r hr => (h r hr).1) (fun r hr => (h r hr).2)
    (Metric.mem_closedBall_self (by norm_num)) (y := q) (by simpa [dist_eq_norm])
  simpa [dir_eq hp, dir_eq hq] using hm

namespace Dial.Pass

variable {d : Dial} {rho γ b ε : ℝ} {ok : Sector.Rule} (h : d.Pass rho ok γ b ε)
  {x : V 3} (hx : rad x ≤ rho) (hp : rad p = 1) (hq : rad q = 1)
include h hx hp hq

lemma angle :
    ‖d.angle b x q - d.angle b x p‖ ∈ Icc (0.5 * ‖q - p‖) (2 * ‖q - p‖) := by
  have e : ‖(d.angle b x q + q) - (d.angle b x p + p)‖ ≤ 0.5 * ‖q - p‖ := by
    rcases le_total 0.25 ‖q - p‖ with he | he
    · exact (norm_sub_le ..).trans
        (by linarith [(h.test x hx p hp).aim, (h.test x hx q hq).aim])
    have ha := on_unit (d.angle b x + dir) (by norm_num : (0 : ℝ) ≤ 0.0001)
      (fun r hr => ⟨(h.test x hx r hr).diff.add (differentiableAt_dir (un_ne hr)),
        (h.test x hx r hr).aim_deriv.le⟩) hp hq he
    rw [Pi.add_apply, Pi.add_apply, dir_eq hp, dir_eq hq] at ha
    exact ha.trans (by gcongr; norm_num)
  rw [add_sub_add_comm, ← sub_neg_eq_add] at e
  obtain ⟨hl, hu⟩ := abs_le.mp ((abs_norm_sub_norm_le ..).trans e)
  rw [norm_neg] at hl hu
  exact ⟨by linarith, by linarith⟩

lemma bag (hc : ‖q - p‖ ≤ 0.25) :
    ‖d.bag b x q - d.bag b x p‖ ≤ ε * 6 * ‖q - p‖ :=
  on_unit _ h.pos.le (fun r hr => ⟨(h.test x hx r hr).diff_bag,
    (h.test x hx r hr).light_deriv.le⟩) hp hq hc

lemma stamp (hc : ‖q - p‖ ≤ 0.25) :
    ‖d.stamp b x q - d.stamp b x p‖ ≤ ε * 6 * ‖q - p‖ :=
  on_unit _ h.pos.le (fun r hr => ⟨(h.test x hx r hr).diff_stamp,
    (h.test x hx r hr).flat.le⟩) hp hq hc

end Dial.Pass

end

lemma load_zero (n : Neck) (ξ : V 2) : Dial.loadFor n ξ 0 = 0 := by
  funext i; simp [Dial.loadFor]

lemma zLoad_hit (d : Dial) (b : ℝ) (x p : V 3) :
    d.zLoad (d.z b x p) (d.u b x p) =
      Dial.loadFor d.n (stereo (d.z b x p)) (d.bag b x p) := by
  funext i
  simp [Dial.zLoad, Dial.load, Dial.loadFor, Dial.bag, smul_dotProduct, Dial.ν]
  ring

namespace Mission

variable (m : Mission)

lemma load_cd (z : V 2 × V 3 × ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (Dial.loadFor m.n)) z := by
  have hp := (param_cd 1).comp (contDiff_fst (F := V 3 × ℝ))
  have ho := ((m.offset_cd (param_unit z.1)).fderiv_right
    (by decide : (1 : ℕ∞ω) + 1 ≤ ∞)).comp z hp.contDiffAt
  have hd := (param_cd ∞).fderiv_right (by decide : (1 : ℕ∞ω) + 1 ≤ ∞)
  refine contDiffAt_pi.mpr fun i => ?_
  have hv : ContDiff ℝ 1 (fun z : V 2 × V 3 × ℝ => fderiv ℝ param z.1 (Pi.single i 1)) :=
    (hd.comp contDiff_fst).clm_apply contDiff_const
  exact (contDiff_snd.fst.dotProduct ((cd_cross _).comp (hp.prodMk hv))).contDiffAt.add
    (contDiff_snd.snd.contDiffAt.mul (ho.clm_apply hv.contDiffAt))

lemma loadDeriv (ξ v : V 2) :
    fderiv ℝ (Function.uncurry (Dial.loadFor m.n)) (ξ, 0) (v, 0) = 0 := by
  let i := ContinuousLinearMap.inl ℝ (V 2) (V 3 × ℝ)
  have h := (((m.load_cd _).differentiableAt one_ne_zero).hasFDerivAt.comp ξ
    i.hasFDerivAt).fderiv
  rw [show Function.uncurry (Dial.loadFor m.n) ∘ ⇑i = (fun _ => 0) from funext (load_zero m.n)] at h
  exact (DFunLike.congr_fun h.symm v).trans (by simp)

namespace Crossing

variable {m} (w : m.Crossing) {x p p' : Hy (V 3)} {ξ : V 2}
  (hx : Ev (rad x ≤ m.rho)) (hp : Ev (rad p = 1))
  (hs : Near (𝓝 ξ) (stereo (m.d.z w.level x p)))
include w hx hp

lemma bag : Near (𝓝 0) (m.d.bag w.level x p) := by
  refine squeeze_zero_norm' ?_ w.tiny.tendsto
  filter_upwards [w.pass, hx, hp] with _ h hx hp using (h.test _ hx _ hp).light.le

include hs

lemma load :
    Near (𝓝 0) (m.d.zLoad (m.d.z w.level x p) (m.d.u w.level x p)) := by
  have h := (hs.prodMk (w.bag hx hp)).map (m.load_cd (ξ, 0)).continuousAt
  rw [Function.uncurry_apply_pair, load_zero] at h
  simpa only [zLoad_hit]

omit w hx hp hs

lemma norm_tiny {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e k : Hy ℝ} (he : Ev (0 < e)) (hk : Near (𝓝 0) k) {x : Hy E} (hx : Ev (‖x‖ ≤ k * e)) :
    Near (𝓝 0) (e⁻¹ • x) := by
  refine squeeze_zero_norm' ?_ hk.tendsto
  filter_upwards [he, hx] with i he hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he.le), inv_mul_le_iff₀ he]
  rwa [mul_comm]

include w hx hp
variable (hp' : Ev (rad p' = 1)) (hs' : Near (𝓝 ξ) (stereo (m.d.z w.level x p')))
include hp'

lemma tangent (hd : Ev (0 < ‖p' - p‖)) :
    ∃ v : V 3, v ≠ 0 ∧ Near (𝓝 v)
      (‖p' - p‖⁻¹ • (m.d.angle w.level x p' - m.d.angle w.level x p)) := by
  have he : Ev (‖‖p' - p‖⁻¹ • (m.d.angle w.level x p' - m.d.angle w.level x p)‖ ∈
      Icc 0.5 2) := by
    filter_upwards [w.pass, hx, hp, hp', hd] with i h hx hp hp' hd
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_eq_div, mem_Icc,
      le_div_iff₀ hd, div_le_iff₀ hd]
    exact h.angle hx hp hp'
  obtain ⟨v, -, hn⟩ := (isCompact_closedBall 0 2).exists_near
    (he.mono fun h => mem_closedBall_zero_iff.mpr h.2)
  exact ⟨v, norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hn.norm.closed isClosed_Icc he).1), hn⟩

include hs hs'

theorem secant
    (hc : Ev (OnChart (m.d.z w.level x p)))
    (hc' : Ev (OnChart (m.d.z w.level x p')))
    (hz : ξ ∈ m.zone)
    (hd : Ev (0 < ‖p' - p‖)) :
    Near (𝓝 0) ‖p' - p‖ ∧
    Near (𝓝 0) (‖p' - p‖⁻¹ * (m.d.stamp w.level x p' - m.d.stamp w.level x p)) ∧
    ∃ v : V 2, v ≠ 0 ∧
      Near (𝓝 v) (‖p' - p‖⁻¹ •
        (stereo (m.d.z w.level x p') - stereo (m.d.z w.level x p))) ∧
      Near (𝓝 0) (‖p' - p‖⁻¹ •
        (m.d.zLoad (m.d.z w.level x p') (m.d.u w.level x p') -
         m.d.zLoad (m.d.z w.level x p) (m.d.u w.level x p))) := by
  have na : Near (𝓝 (param ξ)) (m.d.angle w.level x p) :=
    (hs.map (param_cd 1).continuous.continuousAt).congr (hc.mono fun h => h.eq)
  have na' : Near (𝓝 (param ξ)) (m.d.angle w.level x p') :=
    (hs'.map (param_cd 1).continuous.continuousAt).congr (hc'.mono fun h => h.eq)
  have nd : Near (𝓝 0) ‖p' - p‖ := by
    have h := (na'.sub na).norm.tendsto.const_mul 2
    rw [sub_self, norm_zero, mul_zero] at h
    refine squeeze_zero' (hd.mono fun h => h.le) ?_ h
    filter_upwards [w.pass, hx, hp, hp'] with i h hx hp hp'
    linarith [(h.angle hx hp hp').1]
  have ne : Near (𝓝 0) (w.ε * 6) := by simpa using w.tiny.mul (.const 6)
  have hclose := nd.mem (Iic_mem_nhds (show (0 : ℝ) < 0.25 by norm_num))
  refine ⟨nd, norm_tiny hd ne ?_, ?_⟩
  · filter_upwards [w.pass, hx, hp, hp', hclose] with i h hx hp hp' h'
    exact h.stamp hx hp hp' h'
  obtain ⟨u, hu, nu⟩ := w.tangent hx hp hp' hd
  let v := fderiv ℝ proj (param ξ) u
  have hnorth : param ξ ≠ Neck.north :=
    sub_ne_zero.mp (rad_pos_iff.mp (m.γ_pos.trans hz.1))
  have hproj : ContDiffAt ℝ 1 proj (param ξ) :=
    sph.contDiffAt_proj _ 1 (denominator (param_unit _) hnorth)
  have nv : Near (𝓝 v) (‖p' - p‖⁻¹ •
      (stereo (m.d.z w.level x p') - stereo (m.d.z w.level x p))) :=
    hproj.tendsCAt.tendsto_smul_sub na.tendsto na'.tendsto nu.tendsto
  refine ⟨v, ?_, nv, ?_⟩
  · intro hv
    have hv' := (param_cd 1).contDiffAt.tendsCAt.tendsto_smul_sub
      hs.tendsto hs'.tendsto nv.tendsto
    rw [hv, map_zero] at hv'
    apply hu
    exact tendsto_nhds_unique nu.tendsto (hv'.congr' (by
      filter_upwards [hc, hc'] with i hc hc'
      rw [hc.eq, hc'.eq]; rfl))
  · have nbag : Near (𝓝 0) (‖p' - p‖⁻¹ •
        (m.d.bag w.level x p' - m.d.bag w.level x p)) := by
      apply norm_tiny hd ne
      filter_upwards [w.pass, hx, hp, hp', hclose] with i h hx hp hp' h'
      exact h.bag hx hp hp' h'
    have h := (m.load_cd (ξ, 0)).tendsCAt.tendsto_smul_sub
      (hs.prodMk (w.bag hx hp)).tendsto (hs'.prodMk (w.bag hx hp')).tendsto
      (v := (v, 0)) (c := fun i => ‖@p' i - @p i‖⁻¹) (nv.prodMk nbag).tendsto
    rw [m.loadDeriv] at h
    simp only [zLoad_hit]
    exact h

end Crossing
end Mission

/-! ## Between the gates

The rear cap here is at new radius 0.203; use the slightly larger rim
0.204 to have room for lens arguments. From wall to rim we restrict
to angles with clearance from the poles.
-/

def Clear (γ : ℝ) (θ : V 3) : Prop :=
  γ ≤ rad (θ - Neck.north) ∧ γ ≤ rad (θ + Neck.north)

lemma closed_clear (γ : ℝ) : IsClosed {θ | Clear γ θ} :=
  (isClosed_le continuous_const (continuous_rad.comp (continuous_id.sub continuous_const))).inter
    (isClosed_le continuous_const (continuous_rad.comp (continuous_id.add continuous_const)))

lemma Outside.clear {γ : ℝ} {θ} (h : Outside γ θ) : Clear γ θ := ⟨h.1.le, h.2.le⟩

lemma Clear.outside {γ γ' : ℝ} {θ} (h : Clear γ θ) (hl : γ' < γ) :
    Outside γ' θ := ⟨hl.trans_le h.1, hl.trans_le h.2⟩

lemma Clear.ne {γ : ℝ} {θ} (h : Clear γ θ) (hl : 0 < γ) : θ ≠ Neck.north :=
  sub_ne_zero.mp (rad_pos_iff.mp (hl.trans_le h.1))

namespace Dial

def gap (d : Dial) (b : ℝ) : Set (V 4) :=
  X ∩ lat ⁻¹' Icc (cut b) (cut d.rim)

def hall (d : Dial) (γ b : ℝ) : Set (V 4) :=
  d.gap b ∩ aim ⁻¹' {θ | Clear (2 * γ) θ}

structure Bridge (d : Dial) (γ b : ℝ) : Prop where
  setup : d.SetUp
  base : Cyl.Base d.g
  γ_pos : 0 < γ
  wall : b ∈ Ioo 0.162 0.17
  before : b < d.adjust.r 0.169
  far : d.rim < 0.19
  cap : Sector.Gate d.cap d.g
  rim : Sector.Gate d.rim d.g
  floor : ∀ y ∈ d.gap b, d.b.l ^ 2 ≤ d.r y

def LitHall (d : Dial) (γ b : ℝ) : Prop :=
  ∀ y ∈ d.hall γ b, d.Lit y

lemma gap_belt {d : Dial} {b} (hb : 0.15 < b) (hf : d.rim < 0.19)
    (hr : 0.14 ≤ d.rim) {y} (hy : y ∈ d.gap b) :
    InBelt y ∧ radius y ∈ Icc b d.rim := by
  have hm := mem_domI_of_lat hy.1 (lt_of_le_of_lt hy.2.2 (cut_lt_one (by linarith)))
  have hlat : lat (ofE (toE y)) ∈ Icc (cut b) (cut d.rim) := by rw [ofE_toE hm]; exact hy.2
  have hl := (le_lat_ofE (radiusAt_half.le.trans (by linarith))).mp hlat.1
  have hu := (lat_ofE_le (radiusAt_half.le.trans (by linarith))).mp hlat.2
  exact ⟨⟨hm, hb.trans_le hl, hu.trans_lt hf⟩, hl, hu⟩

lemma cap_lt (d : Dial) : d.cap < d.rim := d.adjust.strictMono_r (by norm_num)

namespace Bridge

variable {d : Dial} {γ b : ℝ} (h : d.Bridge γ b) {y : V 4}
include h

lemma belt_pos : 0.15 < b := lt_trans (by norm_num) h.wall.1
lemma before_cap : b < d.cap := h.before.trans (d.adjust.strictMono_r (by norm_num))

lemma in_belt (hy : y ∈ d.gap b) : InBelt y :=
  (gap_belt h.belt_pos h.far h.rim.large hy).1

lemma range (hy : y ∈ d.gap b) : radius y ∈ Icc b d.rim :=
  (gap_belt h.belt_pos h.far h.rim.large hy).2

lemma chart (hy : y ∈ d.hall γ b) : OnChart y :=
  ⟨h.in_belt hy.1, Clear.ne hy.2 (by linarith [h.γ_pos])⟩

lemma positive (hy : y ∈ d.gap b) : 0 < d.r y :=
  (pow_pos h.setup.pos 2).trans_le (h.floor _ hy)

lemma knob (hy : y ∈ d.gap b) : d.knob (d.clock y) ∈ Icc 0 1 := by
  have hl := h.setup.pos
  have hr : 0 < root (d.clock y) := exp_pos _
  refine ⟨div_nonneg (sqrt_nonneg _) hr.le, (div_le_one hr).mpr ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hr.le
  rw [Dial.root_eq (h.positive hy), show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt hl.le]
  exact h.floor _ hy

lemma interior (hy : y ∈ d.hall γ b) (hc : Outside (2 * γ) (aim y))
    (hb : y ∈ Sector.before d.rim) :
    ∀ᶠ z in 𝓝 y, cut b ≤ lat z → z ∈ d.hall γ b := by
  filter_upwards [Sector.isOpen_before.mem_nhds hb,
    (h.in_belt hy.1).aim_cd.continuousAt ((outside_open _).mem_nhds hc)] with z hz hc
  exact fun hl => ⟨⟨hz.1, hl, le_of_lt hz.2⟩, Outside.clear hc⟩

end Bridge
end Dial

/-! ### Clock region on the lit hall -/

namespace Dial

open Classical in
def patch (d : Dial) (y : V 4) := if y ∈ domI then -d.r y else 0

lemma patch_eq (d : Dial) {y : V 4} (hy : InBelt y) :
    d.patch =ᶠ[𝓝 y] fun z => -d.r z := by
  filter_upwards [isOpen_domI.mem_nhds hy.1] with z hz
  rw [patch, ite_eq_left hz]

lemma aim_dy (k : ℤ) (y : V 4) : aim (dy k y) = aim y := by
  rw [aim, dy, sp_smul, dir_smul (by positivity)]
  rfl

lemma patch_dy (d : Dial) (k : ℤ) (y : V 4) : d.patch (dy k y) = d.patch y := by
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have h : dy k y ∈ domI ↔ y ∈ domI := by
    simp [dy, domI, sp_smul, hp.ne', mul_neg_iff, hp, hp.not_gt]
  by_cases hy : y ∈ domI
  · have he : radius (dy k y) = radius y := by
      rw [← ofE_toE hy, dy, ← exp_log hp, ← tx_sp (toE y), ← ofE_shift]
      simp [radius]
    rw [patch, patch, ite_eq_left (h.mpr hy), ite_eq_left hy, r, he, aim_dy]
    rfl
  rw [patch, patch, ite_eq_right (h.not.mpr hy), ite_eq_right hy]

lemma Bridge.region [ChangeAPI] {d : Dial} {γ b} (h : d.Bridge γ b)
    (hl : d.LitHall γ b) :
    ClockRegion 1 d.g (d.hall γ b) d.patch where
  period_pos := by decide
  echo := (h.setup.station.css.loops 1).echo
  live := h.setup.live
  subset := fun _ hy => hy.1.1
  compact l r := by
    have hg : IsCompact (band l r ∩ d.gap b) := by
      have hc := isCompact_band (n := 4) l r
      rw [gap, ← inter_assoc, inter_eq_self_of_subset_left (band_subset_X ..)]
      have hlat : ContinuousOn lat (band l r) := fun _ hy =>
        (contDiffAt_lat (k := 1) hy.1).continuousAt.continuousWithinAt
      exact hc.of_isClosed_subset
        (hlat.preimage_isClosed_of_isClosed hc.isClosed isClosed_Icc) inter_subset_left
    have ha : ContinuousOn aim (band l r ∩ d.gap b) := fun _ hy =>
      (h.in_belt hy.2).aim_cd.continuousAt.continuousWithinAt
    rw [hall, ← inter_assoc]
    exact hg.of_isClosed_subset
      (ha.preimage_isClosed_of_isClosed hg.isClosed (closed_clear _)) inter_subset_left
  invariant k := by simp [MapsTo, hall, gap, lat_dy, dy_eq_zero, aim_dy]
  repeatClock := patch_dy _ _
  cd y hy := ((h.setup.r_cd (h.in_belt hy.1)).neg.of_le (by decide)).congr_of_eventuallyEq
    (patch_eq _ (h.in_belt hy.1))
  rises y hy := by
    unfold Rising
    rw [(patch_eq d (h.in_belt hy.1)).fderiv_eq]
    exact h.setup.rising (hl y hy)

end Dial

/-! ### The bridge is lit -/

namespace Mission

variable (m : Mission)

lemma gate {r : ℝ} (hr : r ∈ Icc 0.203 0.204) :
    Ev (Sector.Gate (m.d.adjust.r r) m.d.g) := by
  have he := (m.adjust (Icc_subset_Icc (by norm_num) le_rfl hr)).mem
    (Ioi_mem_nhds (show (0.145 : ℝ) < 0.17 by norm_num))
  filter_upwards [he, m.shoulders, m.setup, m.base_d, m.ratio_mem]
    with _ hr' hs hd hb ht
  refine gate_radial hb hd.live hr' ((Rechart.radial m.d.adjust _ r).mp
    (hs.rear_radial hd.double ht m.ample.1 m.large
      (Icc_subset_Icc (by norm_num) le_rfl hr) ?_))
  exact le_trans (by linarith [m.large] : m.K ≤ m.C * 0.01)
    ((mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by linarith [m.C_large])).trans
      (le_abs_self _))

namespace Crossing
variable {m} (w : m.Crossing)
include w

lemma near : Near (𝓝 0.17) w.level := by
  have h := w.tiny.tendsto.const_sub 0.17
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (w.pass.mono fun h => by linarith [h.gap])
    (w.pass.mono fun h => h.level.2.le)

lemma bridge : Ev (m.d.Bridge m.γ w.level) := by
  have hf := (m.adjust (r := 0.204) (by norm_num)).mem
    (Iio_mem_nhds (show (0.17 : ℝ) < 0.19 by norm_num))
  filter_upwards [m.setup, m.base_d, w.pass, m.gate (r := 0.203) (by norm_num),
    m.gate (r := 0.204) (by norm_num), m.ratio_mem, hf] with i hd hb hp hc hr ht hf
  refine ⟨hd, hb, m.γ_pos, hp.level, hp.before, hf, hc, hr, fun y hy => ?_⟩
  obtain ⟨he, -, hl⟩ := Dial.gap_belt (lt_trans (by norm_num) hp.level.1) hf hr.large hy
  have hx : m.d.b.l ^ 2 * (-m.C * (0.204 - 0.17)) ≤ m.d.meter.toX (radius y) :=
    (rear_x hd.double ht (by norm_num)).ge.trans (toX_anti hd.double hl)
  show _ ≤ _ + _ * (m.C + offset m.n (aim y))
  exact le_trans (by
      rw [← mul_add]; exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [m.C_large]))
    (add_le_add hx (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (m.offset_nonneg he.aim_unit)) (sq_nonneg _)))

variable {y : Hy (V 4)} (hy : Ev (y ∈ m.d.hall m.γ w.level))
include hy

lemma chart : Ev (OnChart y) := by
  filter_upwards [w.bridge, hy] with _ h hy using h.chart hy

lemma radius_near : Near (𝓝 0.17) (radius y) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' w.near.tendsto
    (m.adjust (r := 0.204) (by norm_num)).tendsto ?_ ?_
  · filter_upwards [w.bridge, hy] with _ h hy using (h.range hy.1).1
  · filter_upwards [w.bridge, hy] with _ h hy using (h.range hy.1).2

lemma aim_near : ∃ θ, rad θ = 1 ∧ Near (𝓝 θ) (aim y) :=
  (isCompact_rad_eq 1).exists_near ((w.chart hy).mono fun h => h.1.aim_unit)

lemma stereo_near : ∃ ξ ∈ m.zone, Near (𝓝 ξ) (stereo y) := by
  obtain ⟨θ, ht, na⟩ := w.aim_near hy
  have hc : Clear (2 * m.γ) θ := na.closed (closed_clear _) (hy.mono fun h => h.2)
  have ns := na.map (sph.contDiffAt_proj _ 1
    (denominator ht (hc.ne (by linarith [m.γ_pos])))).continuousAt
  have he := tendsto_nhds_unique
    (ns.map (param_cd 1).continuous.continuousAt).tendsto
    (na.congr ((w.chart hy).mono fun h => h.eq.symm)).tendsto
  exact ⟨_, show Outside m.γ (param _) from
    (he.symm ▸ hc.outside (by linarith [m.γ_pos])), ns⟩

lemma r_near : Near (𝓝 0) (m.d.r y) := by
  obtain ⟨θ, ht, na⟩ := w.aim_near hy
  have ho := na.map (m.offset_cd ht).continuousAt
  have h := (m.x_near (w.radius_near hy)).tendsto.add
    ((m.focus.tiny.tendsto.pow 2).mul (ho.tendsto.const_add m.C))
  rw [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero,
    show (meterE m.S).toX 0.17 = 0 by simp [Meter.toX, meterE]] at h
  exact h

lemma root_tiny : Near (𝓝 0) (root (m.d.clock y)) := by
  have h := (w.r_near hy).tendsto.sqrt.sqrt
  rw [sqrt_zero, sqrt_zero] at h
  apply h.congr'
  filter_upwards [w.bridge, hy] with i hb hy
  conv_lhs =>
    rw [← Dial.root_eq (hb.positive hy.1), show 4 = 2*2 by rfl, pow_mul, sqrt_sq (sq_nonneg _)]
  exact sqrt_sq (exp_pos _).le

omit hy

lemma lit : Ev (m.d.LitHall m.γ w.level) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨ξ, hz, ns⟩ := w.stereo_near hy
  have hu : Ev (m.d.knob (m.d.clock y) ∈ Icc 0 1) := by
    filter_upwards [w.bridge, hy] with _ h hy using h.knob hy.1
  obtain ⟨u, -, nu⟩ := isCompact_Icc.exists_near hu
  filter_upwards [m.scale_bright (w.root_tiny hy) hz ns nu, w.bridge, hy] with _ h hb hy
  exact ⟨hb.chart hy, hb.positive hy.1, h⟩

end Crossing
end Mission

/-! ## Clock reparametrization -/

lemma inverse_slope {s τ : ℝ → ℝ} {I J : Set ℝ} {x a : ℝ}
    (hc : IsCompact I) (hs : ContinuousOn s I)
    (hm : MapsTo τ J I) (hl : LeftInvOn τ s I) (hr : LeftInvOn s τ J)
    (hx : x ∈ J) (hd : HasDerivAt s a (τ x)) (ha : a ≠ 0) :
    HasDerivWithinAt τ a⁻¹ J x := by
  have hτ : Tendsto τ (𝓝[J \ {x}] x) (𝓝[≠] τ x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_nhds.mpr (fun U hu hx' => ?_), ?_⟩
    · have hi := ((hc.diff hu).image_of_continuousOn (hs.mono sdiff_subset)).isClosed
      have hn : x ∈ (s '' (I \ U))ᶜ := by
        rintro ⟨t, ⟨ht, htu⟩, rfl⟩
        exact htu (hl ht ▸ hx')
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hi.isOpen_compl.mem_nhds hn),
        self_mem_nhdsWithin] with y hy hj
      by_contra hn'
      exact hy ⟨_, ⟨hm hj.1, hn'⟩, hr hj.1⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun he => hy.2 ((hr hy.1).symm.trans ((congrArg s he).trans (hr hx)))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  apply (((hasDerivAt_iff_tendsto_slope.mp hd).comp hτ).inv₀ ha).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [slope_def_field, hr hy.1, hr hx]

namespace Dial

lemma knob_deriv (d : Dial) (t : ℝ) : HasDerivAt d.knob (d.knob t / 4) t := by
  have h := (hasDerivAt_const t (√d.b.l)).div ((hasDerivAt_id' t).neg.div_const 4).exp
    (exp_pos _).ne'
  convert h using 1 <;> try rfl
  simp only [knob, blend, root, Pi.neg_apply]
  field_simp
  ring

def Segment (d : Dial) (a b : ℝ) (x z y w : V 2) : Prop :=
  a ≤ b ∧ Lyap.Ramp d.knob (Icc a b) ∧ ∃ ξ ζ,
    Lyap.Runs d.law d.knob ξ ζ (Icc a b) ∧
    ξ a = x ∧ ζ a = z ∧ ξ b = y ∧ ζ b = w

lemma reparam {d : Dial} {s ν : ℝ → ℝ} {ξ ζ : ℝ → V 2} {a b : ℝ}
    (hab : a ≤ b) (hp : 0 < ν a)
    (hk : ∀ t ∈ Icc a b, d.knob (s t) ∈ Ioc 0 1)
    (h : ∀ t ∈ Icc a b, d.LawAt s ξ ν ζ t) :
    d.Segment (s a) (s b) (ξ a) (ζ a) (ξ b) (ζ b) := by
  choose r hr hs hn hξ using h
  have hp' : MonotoneOn ν (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hn t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hn t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hn t (interior_subset ht)).deriv.ge)
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hc : ContinuousOn s (Icc a b) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have hi := strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun t ht =>
    (hr t _).trans_eq (hs t (interior_subset ht)).deriv.symm
  have hj : SurjOn s (Icc a b) (Icc (s a) (s b)) := intermediate_value_Icc hab hc
  let τ := Function.invFunOn s (Icc a b)
  have hl : LeftInvOn τ s (Icc a b) := hi.injOn.leftInvOn_invFunOn
  refine ⟨hi.monotoneOn ha hb hab, ?_, ξ ∘ τ, ζ ∘ τ, ?_, by simp [hl ha, hl hb]⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := hj hx
    exact ⟨hk t ht, (d.knob_deriv _).hasDerivWithinAt⟩
  · intro x hx
    have ht : τ x ∈ Icc a b := hj.mapsTo_invFunOn hx
    have he : s (τ x) = x := hj.rightInvOn_invFunOn hx
    have hd := inverse_slope isCompact_Icc hc hj.mapsTo_invFunOn hl hj.rightInvOn_invFunOn hx
      (hs (τ x) ht) (hr _ ht).ne'
    have hz := hξ (τ x) ht (hp.trans_le (hp' ha ht ht.1))
    rw [he] at hz
    simpa only [Function.comp_apply, inv_smul_smul₀ (hr _ ht).ne'] using And.intro
      (hz.1.scomp_hasDerivWithinAt x hd) (hz.2.scomp_hasDerivWithinAt x hd)

/-! ## Paths in the lit hall -/

variable (d : Dial)

structure ReadyShot (rho γ b : ℝ) (x p : V 3) : Prop where
  rad_le : rad x ≤ rho
  unit : rad p = 1
  outside : Outside (4 * γ) (d.angle b x p)

structure Path (rho γ b : ℝ) (x p : V 3) (t : ℝ) : Prop extends d.ReadyShot rho γ b x p where
  le : d.hit b x p ≤ t
  lives : Through (met d.g) X (start x) (shot x p) t
  span : ∀ u ∈ Icc (d.hit b x p) t, d.pointAt x p u ∈ d.hall γ b

def time (x p : V 3) (t : ℝ) := d.clock (d.pointAt x p t)
def ξ (x p : V 3) (t : ℝ) := stereo (d.pointAt x p t)
def ζ (x p : V 3) (t : ℝ) := d.zLoad (d.pointAt x p t) (d.mom x p t)
def conserved (x p : V 3) (t : ℝ) := d.energy (d.pointAt x p t) (d.mom x p t)

namespace Path
variable {d} {rho γ b ε : ℝ} {ok : Sector.Rule} {x p : V 3} {t : ℝ}
    (k : d.Path rho γ b x p t)
include k

lemma left : d.z b x p ∈ d.hall γ b := k.span _ ⟨le_rfl, k.le⟩
lemma right : d.pointAt x p t ∈ d.hall γ b := k.span _ ⟨k.le, le_rfl⟩

lemma segment [ChangeAPI] (hp : d.Pass rho ok γ b ε)
    (hb : d.Bridge γ b) (hl : d.LitHall γ b) :
    d.Segment (d.stamp b x p) (d.time x p t)
      (stereo (d.z b x p)) (d.zLoad (d.z b x p) (d.u b x p)) (d.ξ x p t) (d.ζ x p t) := by
  have hf := (hp.scout.exit k.rad_le (un_ne k.unit)).spec.1
  refine reparam (s := d.time x p) (ν := d.conserved x p) (ξ := d.ξ x p) (ζ := d.ζ x p) k.le
    (hp.test _ k.rad_le _ k.unit).energy_pos (fun u hu => ⟨?_, (hb.knob (k.span u hu).1).2⟩)
    (fun u hu => hb.setup.ray_law (k.lives.lives.sub ?_) (hl _ (k.span u hu)))
  · exact div_pos (sqrt_pos.mpr hb.setup.pos) (exp_pos _)
  · exact Icc_subset_uIcc ⟨hf.le.trans hu.1, hu.2⟩

end Path

def peak (y : V 4) := (d.clock y, stereo y)

def ClearPass (rho γ b : ℝ) : Prop :=
  ∀ x p t, d.Path rho γ b x p t → Outside (3 * γ) (aim (d.pointAt x p t))

def Separate (rho γ b : ℝ) : Prop :=
  ∀ x p p' t, d.Path rho γ b x p t → d.Path rho γ b x p' t →
    d.b.l * ‖p' - p‖ ≤ ‖d.peak (d.pointAt x p' t) - d.peak (d.pointAt x p t)‖

end Dial

/-! ## Stability of rays and of ray separation -/

namespace Mission.Crossing

variable {m : Mission} (w : m.Crossing)
include w

def Walk (x p : Hy (V 3)) (t : Hy ℝ) : Prop :=
  Ev (m.d.Path m.rho m.γ w.level x p t)

namespace Walk
variable {w} {x p : Hy (V 3)} {t : Hy ℝ} (k : w.Walk x p t)
include k

lemma start : Ev (rad x ≤ m.rho) := Ev.mono k (·.rad_le)
lemma unit : Ev (rad p = 1) := Ev.mono k (·.unit)
lemma left : Ev (m.d.z w.level x p ∈ m.d.hall m.γ w.level) := Ev.mono k (·.left)
lemma right : Ev (m.d.pointAt x p t ∈ m.d.hall m.γ w.level) := Ev.mono k (·.right)

lemma shape :
    Lyap.Shape 2 m.d.law m.field (Icc (m.d.stamp w.level x p) (m.d.time x p t)) m.zone := by
  refine m.shape (h := root) (fun r hr => ?_) (fun _ _ => .of_forall (exp_pos _).ne')
  refine squeeze_zero' (.of_forall (fun _ => (exp_pos _).le)) ?_ (w.root_tiny k.left).tendsto
  filter_upwards [hr] with i hr
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr.1) (by norm_num))

variable [ChangeAPI] {ξ : V 2} (hz : ξ ∈ m.zone)
    (hs : Near (𝓝 ξ) (stereo (m.d.z w.level x p)))
include hz hs

lemma trail :
    ∃ u v : Hy (ℝ → V 2),
      Lyap.Trail m.d.law m.field m.zone m.d.knob ξ u v
        (m.d.stamp w.level x p) (m.d.time x p t) ∧
      Ev (u (m.d.stamp w.level x p) = stereo (m.d.z w.level x p)) ∧
      Ev (v (m.d.stamp w.level x p) =
        m.d.zLoad (m.d.z w.level x p) (m.d.u w.level x p)) ∧
      Ev (u (m.d.time x p t) = m.d.ξ x p t) := by
  have h : Ev (m.d.Segment (m.d.stamp w.level x p) (m.d.time x p t)
      (stereo (m.d.z w.level x p)) (m.d.zLoad (m.d.z w.level x p) (m.d.u w.level x p))
      (m.d.ξ x p t) (m.d.ζ x p t)) := by
    filter_upwards [k, w.pass, w.bridge, w.lit] with _ k h i j using k.segment h i j
  simp only [Dial.Segment, ev_and, ev_exists] at h
  obtain ⟨hl, hr, u, v, he, hu, hv, hu', -⟩ := h
  exact ⟨u, v, ⟨hl, k.shape, hz, hr, he, hs.congr (hu.mono (·.symm)),
    (w.load k.start k.unit hs).congr (hv.mono (·.symm))⟩, hu, hv, hu'⟩

lemma near : Near (𝓝 ξ) (m.d.ξ x p t) := by
  obtain ⟨_, _, h, -, -, e⟩ := k.trail hz hs
  exact (h.near (h.le.mono right_mem_Icc.mpr)).1.congr e

lemma separate {p' : Hy (V 3)} (k' : w.Walk x p' t)
    (hs' : Near (𝓝 ξ) (stereo (m.d.z w.level x p')))
    (hd : Ev (0 < ‖p' - p‖))
    (ht : Near (𝓝 0) (‖p' - p‖⁻¹ * (m.d.time x p' t - m.d.time x p t))) :
    ¬ Near (𝓝 0) (‖p' - p‖⁻¹ • (m.d.ξ x p' t - m.d.ξ x p t)) := by
  intro hn
  obtain ⟨nd, na, v, hv, nx, nz⟩ :=
    w.secant k.start k.unit hs k'.unit hs' (w.chart k.left) (w.chart k'.left) hz hd
  obtain ⟨_, _, h, a, b, c⟩ := k.trail hz hs
  obtain ⟨_, _, h', a', b', c'⟩ := k'.trail hz hs'
  have n := h.secant h' nd (hd.mono (·.ne')) na ht
    (nx.congr (by filter_upwards [a, a'] with _ a a'; rw [a, a']))
    (nz.congr (by filter_upwards [b, b'] with _ b b'; rw [b, b']))
  exact hv (tendsto_nhds_unique n.1.tendsto (hn.congr (by
    filter_upwards [c, c'] with _ c c'
    rw [c, c'])).tendsto)

end Walk

variable [ChangeAPI]

lemma clear : Ev (m.d.ClearPass m.rho m.γ w.level) := by
  simp only [Dial.ClearPass, ev_forall, ev_imp]
  intro x p t k
  change w.Walk x p t at k
  obtain ⟨ξ, hz, hs⟩ := w.stereo_near k.left
  have hc := (param_cd 1).continuous.continuousAt (x := ξ)
  have hi := (hs.map hc).congr ((w.chart k.left).mono (·.eq))
  have hf := ((k.near hz hs).map hc).congr ((w.chart k.right).mono (·.eq))
  have ho := hi.closed (closed_clear (4 * m.γ)) (Ev.mono k fun i => i.outside.clear)
  exact hf.mem ((outside_open _).mem_nhds (ho.outside (by linarith [m.γ_pos])))

lemma separate : Ev (m.d.Separate m.rho m.γ w.level) := by
  simp only [Dial.Separate, ev_forall, ev_imp]
  intro x p p' t k k'
  change w.Walk x p t at k
  change w.Walk x p' t at k'
  obtain ⟨ξ, hz, hs⟩ := w.stereo_near k.left
  obtain ⟨ξ', hz', hs'⟩ := w.stereo_near k'.left
  obtain ⟨q, -, nq⟩ := (isCompact_rad_eq 1).exists_near k.unit
  obtain ⟨q', -, nq'⟩ := (isCompact_rad_eq 1).exists_near k'.unit
  have nd := (nq'.tendsto.sub nq.tendsto).norm
  by_contra hb
  have hb := ev_not.mpr hb
  have hd : Ev (0 < ‖p' - p‖) := by
    filter_upwards [hb, w.bridge] with _ hb h using
      pos_of_mul_pos_right (lt_of_le_of_lt (norm_nonneg _) (not_le.mp hb)) h.setup.pos.le
  have ne : Near (𝓝 0)
      (‖p' - p‖⁻¹ • (m.d.peak (m.d.pointAt x p' t) - m.d.peak (m.d.pointAt x p t))) := by
    refine squeeze_zero_norm' ?_ m.focus.tiny.tendsto
    filter_upwards [hb, hd] with _ hb hd
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_eq_div, div_le_iff₀ hd]
    exact (not_le.mp hb).le
  have nx : Near (𝓝 0) (‖p' - p‖⁻¹ • (m.d.ξ x p' t - m.d.ξ x p t)) := ne.map continuous_snd.continuousAt
  have he : ξ' = ξ := by
    have h := nd.smul nx.tendsto
    rw [smul_zero] at h
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((k'.near hz' hs').tendsto.sub (k.near hz hs).tendsto)
      (h.congr' (hd.mono fun i => smul_inv_smul₀ i.ne' _)))
  subst ξ'
  exact k.separate hz hs k' hs' hd (ne.map continuous_fst.continuousAt) nx

end Mission.Crossing

/-! ## Clearing the last gate -/

namespace Dial

/-- Stable package of tests and estimates for this metric. -/
structure Plate (d : Dial) (rho : ℝ) (ok : Sector.Rule) (γ b ε : ℝ) : Prop where
  pass : d.Pass rho ok γ b ε
  bridge : d.Bridge γ b
  region : ClockRegion 1 d.g (d.hall γ b) d.patch
  clear : d.ClearPass rho γ b
  separate : d.Separate rho γ b

namespace Plate
variable {d : Dial} {rho γ b ε : ℝ} {ok : Sector.Rule} (h : d.Plate rho ok γ b ε)
    {x p : V 3} {t : ℝ}
include h

lemma cut_lt : cut b < cut d.cap :=
  cut_strictMonoOn h.pass.gate.pos h.bridge.cap.pos h.bridge.before_cap

lemma cap_lt : cut d.cap < cut d.rim :=
  cut_strictMonoOn h.bridge.cap.pos h.bridge.rim.pos d.cap_lt

lemma ready (hx : rad x ≤ rho) (hp : Sector.Active ok x p) :
    d.ReadyShot rho γ b x p :=
  ⟨hx, hp.1, ((h.pass.test _ hx _ hp.1).clear hp.2).clear.outside
    (by linarith [h.bridge.γ_pos])⟩

variable (hp : d.ReadyShot rho γ b x p)
include hp

lemma wall : Sector.Exit d.g b (start x) (shot x p) :=
  h.pass.scout.exit hp.rad_le (un_ne hp.unit)

lemma reach : ∃ t, d.Path rho γ b x p t ∧ cut d.rim ≤ lat (d.pointAt x p t) := by
  obtain ⟨_, hf, he⟩ := (h.wall hp).spec
  have hz := hf.mono Sector.stage_subset
  have key (t) (hl : d.hit b x p ≤ t)
      (ht : Through (met d.g) (d.hall γ b) (d.hit b x p) (d.state x p (d.hit b x p)) t) :
      d.Path rho γ b x p t ∧
      tx t (ray (met d.g) (d.hit b x p) (d.state x p (d.hit b x p)) t).1 = d.pointAt x p t := by
    have ht' := hz.trans (ht.mono h.region.subset)
    refine ⟨⟨hp, hl, ht', fun u hu => ?_⟩,
      congrArg (fun r => tx t r.1) (hz.lives.comp ht'.lives)⟩
    have hs := ht.sub (Icc_subset_uIcc hu)
    have hs' := hz.trans (hs.mono h.region.subset)
    rw [pointAt, state, ← hz.lives.comp hs'.lives]
    exact hs.finish
  have hm : d.z b x p ∈ d.hall γ b := ⟨⟨hz.finish, he.ge,
    he.le.trans (h.cut_lt.trans h.cap_lt).le⟩,
    (hp.outside.clear.outside (by linarith [h.bridge.γ_pos])).clear⟩
  obtain ⟨t, hl, ht, hu⟩ := h.pass.gate.reach (cap := d.rim) h.region hm he.ge hf.lives.finish.2
    (fun t hl ht hb => h.bridge.interior ht.finish (by
      rw [(key t hl ht).2]
      exact (h.clear _ _ _ (key t hl ht).1).clear.outside (by linarith [h.bridge.γ_pos])) hb)
  exact ⟨t, (key t hl ht).1, (key t hl ht).2 ▸ hu⟩

lemma exit : Sector.Exit d.g d.cap (start x) (shot x p) := by
  obtain ⟨t, k, ht⟩ := h.reach hp
  have hw := h.wall hp
  have hb := (hw.before h.pass.gate).2
  exact h.bridge.cap.exit k.lives (hw.spec.1.le.trans k.le)
    ⟨k.lives.start, lt_trans hb h.cut_lt⟩ (h.cap_lt.le.trans ht)

lemma path (ht : Through (met d.g) X (start x) (shot x p) t)
    (hc : lat (d.pointAt x p t) ∈ Icc (cut b) (cut d.rim)) :
    d.Path rho γ b x p t := by
  have hw := (h.wall hp).spec
  have hl := h.pass.gate.last ht hc.1 hw.2.1
  obtain ⟨s, k, hs⟩ := h.reach hp
  have hu := h.bridge.rim.last k.lives hs
    (h.bridge.rim.future ht (hw.1.le.trans hl) ⟨ht.finish, hc.2⟩)
  exact ⟨hp, hl, ht, fun u hv => k.span u ⟨hv.1, hv.2.trans hu⟩⟩

omit hp

/-! ## Secant bound implies non-refocusing -/

lemma diff_peak {y} (hy : y ∈ d.hall γ b) : DifferentiableAt ℝ d.peak y :=
  have hc := h.bridge.chart hy
  have hr := h.bridge.setup.r_cd hc.1
  ((hr.differentiableAt (by decide)).log (h.bridge.positive hy.1).ne').neg.prodMk
    (hc.cd.differentiableAt (by decide))

omit h in
lemma curve (hu : rad p = 1) {v} (hv : p ⬝ᵥ v = 0) :
    ∃ c : ℝ → V 3, p = c 0 ∧ HasDerivAt c v 0 ∧ ∀ᶠ r in 𝓝 0, rad (c r) = 1 := by
  let f (r : ℝ) := p + r • v
  have he : f 0 = p := by simp [f]
  have hd : HasDerivAt f v 0 := by
    simpa only [f, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have hn := he.trans_ne (un_ne hu)
  refine ⟨dir ∘ f, by simp [he, dir_eq hu], ?_, ?_⟩
  · have hc := (contDiffAt_dir hn).differentiableAt one_ne_zero
    simpa [fderiv_dir (un_ne hu), he, dir_eq hu, hu, hv] using hc.hasFDerivAt.comp_hasDerivAt _ hd
  · filter_upwards [hd.continuousAt.eventually_ne hn] with _ hi using rad_dir hi

include hp

lemma lens (ht : Through (met d.g) X (start x) (shot x p) t)
    (hl : lat (d.pointAt x p t) ∈ Ioo (cut b) (cut d.rim)) :
    Lens (met d.g) (start x) (shot x p) t := by
  intro v hv he
  obtain ⟨c, rfl, hc, hu⟩ := curve hp.unit hv
  let y (r : ℝ) := d.pointAt x (c r) t
  have hs : HasDerivAt (fun r => shot x (c r)) (0, v) 0 := (hasDerivAt_const ..).prodMk hc
  have hy : HasDerivAt y 0 0 := by
    have hf : DifferentiableAt ℝ (fun e => ray (met d.g) (start x) e t) (shot x (c 0)) :=
      (ht.lives.cd1.differentiableAt one_ne_zero).comp
        (f := fun e => (start x, e, t)) _
        ((differentiableAt_const _).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
    have hd := (hasDerivAt_const _ t).tx (deriv_fst (hf.hasFDerivAt.comp_hasDerivAt
      (f := fun r => shot x (c r)) 0 hs))
    unfold phaseD at he
    rw [he] at hd
    simpa [y, pointAt, state, Function.comp_def] using hd
  have k := h.path hp ht (Ioo_subset_Icc_self hl)
  have hd := (h.diff_peak (y := y 0) k.right).hasFDerivAt.comp_hasDerivAt _ hy
  rw [map_zero] at hd
  have ha := (h.pass.test _ hp.rad_le _ hp.unit).diff.continuousAt
  have hb := (contDiffAt_lat (k := 1) ht.finish).continuousAt
  have hk : ∀ᶠ r in 𝓝 0, d.Path rho γ b x (c r) t := by
    have hw : ContinuousAt (fun r => (start x, shot x (c r), t)) 0 :=
      continuousAt_const.prodMk (hs.continuousAt.prodMk continuousAt_const)
    filter_upwards [hw.eventually (ht.eventually isOpen_X),
      hy.continuousAt.eventually (hb (isOpen_Ioo.mem_nhds hl)),
      hu, hc.continuousAt.eventually (ha ((outside_open _).mem_nhds hp.outside))]
      with r hr hy hu ho
    exact h.path ⟨hp.rad_le, hu, ho⟩ hr (Ioo_subset_Icc_self hy)
  have hn : d.b.l * ‖v‖ ≤ ‖(0 : ℝ × V 2)‖ := by
    refine le_of_tendsto_of_tendsto (hc.tendsto_slope.norm.const_mul _)
      hd.tendsto_slope.norm ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hk] with r hr
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.separate _ _ _ _ k hr) (norm_nonneg _)
  rw [norm_zero] at hn
  by_contra hne
  exact hn.not_gt (mul_pos h.bridge.setup.pos (norm_pos_iff.mpr hne))

/-! ## Cone test -/

variable {δ : ℝ} (hδ : δ ≤ γ)
include hδ

lemma avoids (ht : Through (met d.g) (Sector.stage d.cap) (start x) (shot x p) t) :
    d.pointAt x p t ∉ Sector.zone (d.adjust.space '' Neck.locus δ) := by
  rintro ⟨hm, a, ha, he⟩
  have hr := (Neck.locus_radius ha).1
  have hb := radiusAt_half.le.trans (le_trans (by norm_num) h.pass.level.1.le)
  have hl : cut b ≤ lat (d.pointAt x p t) := by
    rw [← ofI_toI hm, le_lat_ofI hb, ← he, Rechart.rad_space]
    exact h.pass.before.le.trans (d.adjust.strictMono_r.monotone hr)
  have hu : lat (d.pointAt x p t) ≤ cut d.cap := ht.finish.2
  have k := h.path hp (ht.mono Sector.stage_subset) ⟨hl, hu.trans h.cap_lt.le⟩
  have hz : aim (d.pointAt x p t) = SmoothBranching.angle a := by
    rw [(h.bridge.chart k.right).1.aim_eq, toE, World.sp_switch, ← he, Rechart.dir_space,
      SmoothBranching.angle, ite_eq_right (by linarith)]
  have ho := (h.clear _ _ _ k).1
  rw [hz] at ho
  linarith [ha.2, h.bridge.γ_pos]

lemma pair {p' : V 3} (hp' : d.ReadyShot rho γ b x p') :
    Sector.PairTest (d.adjust.space '' Neck.locus δ) d.cap d.g (start x) (shot x p) (shot x p') := by
  refine ⟨h.exit hp, fun t hl ht => ⟨h.avoids hp hδ ht, fun hlt => ?_⟩⟩
  have hs := ht.mono Sector.stage_subset
  rcases le_or_gt (lat (d.pointAt x p t)) (cut b) with hb | hb
  · have hw := h.pass.gate.future hs hl ⟨hs.finish, hb⟩
    have ha := allowed_any hp.rad_le (un_ne hp.unit)
    have ha' := allowed_any hp'.rad_le (un_ne hp'.unit)
    refine ⟨Sector.Cone.lens h.pass.scout ha hlt hw, fun ht' he => ?_⟩
    have hw' := h.pass.gate.future (ht'.mono Sector.stage_subset) hl (he ▸ hw.finish)
    have e : dir p = dir p' := Sector.Cone.inj h.pass.scout ha ha' rfl hlt hw hw' he
    rwa [dir_eq hp.unit, dir_eq hp'.unit] at e
  · have hu : lat (d.pointAt x p t) ≤ cut d.cap := ht.finish.2
    have hz := hu.trans_lt h.cap_lt
    refine ⟨h.lens hp hs ⟨hb, hz⟩, fun ht' he => ?_⟩
    have hi : d.pointAt x p t = d.pointAt x p' t := congrArg _ he
    have k := h.path hp hs ⟨hb.le, hz.le⟩
    have k' := h.path hp' (ht'.mono Sector.stage_subset) (by rw [← hi]; exact ⟨hb.le, hz.le⟩)
    have e := h.separate _ _ _ _ k' k
    rw [hi, sub_self, norm_zero] at e
    by_contra hn
    exact e.not_gt (mul_pos h.bridge.setup.pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))

omit hp

lemma cone [ChangeAPI] [LensAPI] (hr : rho ≤ 0.14) :
    Sector.Cone rho ok (Neck.locus δ) 0.203 (d.adjust.fabric d.g) := by
  refine d.adjust.cone h.bridge.base.good h.bridge.setup.station.cd hr
    (by norm_num) (mapsTo_image ..) (Sector.Cone.of_check (fun z hz => ?_))
  have he : exp (-toI z 0) • apex (sp (toI z)) = z := by
    rw [apex, ← ofI_shift, sub_neg_eq_add, zero_add, tx_sp, ofI_toI hz.1]
  have hg : dilate (exp (-toI z 0)) d.g = d.g := h.bridge.setup.station.css _ (exp_pos _)
  rw [← he]
  apply Sector.Check.of_dilate (exp_pos _) (ofI_mem _)
  rw [hg]
  intro p p' hp hp'
  simp only [toI_ofI, sp_tx] at hp hp'
  exact h.pair (h.ready hz.2 hp) hδ (h.ready hz.2 hp')

end Plate
end Dial

/-! ## Conclusion -/

lemma service [ChangeAPI] [LensAPI] : Service := by
  intro m
  obtain ⟨w⟩ := m.crossing
  filter_upwards [w.pass, w.bridge, w.lit, w.clear, w.separate] with i hp hb hl hc hs
  exact Dial.Plate.cone ⟨hp, hb, hb.region hl, hc, hs⟩ m.small
    (m.base.small.le.trans (by norm_num))

public theorem opticsAPI [Sheet.ArenaWindowAPI] [Sheet.GentleTransferAPI] [Sheet.BasinAPI]
    [Sheet.LabelAPI] [ChangeAPI] [LensAPI] : API :=
  ⟨service.plan, rear_pin⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Optics.opticsAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics
