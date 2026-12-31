module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Ir.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Burner
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AttachReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Zephyr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBCounter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor

/-!
# Expansion reserves at the working station

Here the calibration of returns meets the splicing analysis (`Ignition`).
We obtain `Turns` on the east immediately from paired stability. On
the west we first use the Ward argument, with forward solutions
supplied by playback, to secure the reverse system. The
`Counter` preparation applies there thanks to physical rigidity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Mill

set_option autoImplicit false
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Set Filter Ha EAlg Ir
open scoped ENat ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G
local notation "X" => V 4

variable {u v : U} {g : Cyl.Fabric} {P r : ℝ} {z : X}

lemma ricci_zero [GeometryAPI] (cd : ContDiff ℝ 2 v.uncurry)
    (good : Reduced.Good (v.uncurry z)) (vac : weft .e v z = 0) :
    Coord.ricci (phys (met v)) z = 0 := by
  unfold weft at vac
  have h := (ein_zero (gland_cd .e cd.contDiffAt) (gland_det _ good) 0).mp vac
  rw [show phys (met v) = fun x => mat (gland .e v x) by
    funext x
    rw [mat_gland]
    rw [seam, Cyl.scaleLog, Cyl.Ch.sgn, one_mul]
    rfl]
  simpa only [zero_smul] using h

/-! ## Carrying rigidity into the reversed cylinder -/

private def audit (a b : ℝ) : Set X :=
  {z | z 0 ∈ Ioo a b ∧ rad (sp z) < 0.120}

private lemma convex_audit {a b} : Convex ℝ (audit a b) := by
  rintro x ⟨xt, xr⟩ y ⟨yt, yr⟩ _ _ h k eq
  refine ⟨(convex_Ioo a b) xt yt h k eq, ?_⟩
  rw [sp_add, sp_smul, sp_smul]
  apply lt_of_le_of_lt (rad_add_le ..)
  rw [rad_smul, rad_smul, abs_of_nonneg h, abs_of_nonneg k]
  exact convex_Iio (0.120 : ℝ) xr yr h k eq

private lemma sub {a b} (hz : z ∈ audit a b) : sp z ∈ ki :=
  hz.2.le.trans (by norm_num)

private lemma map {a b} (h : a + 0.1 ≤ b) {y : V 3} (hy : rad y = 0.099) :
    MapsTo rev (Metric.ball (tx (-(a+b)/2) y) 0.00001) (audit a b) := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  constructor
  · have ht := (norm_le_pi_norm _ 0).trans_lt hz
    rw [Pi.sub_apply, Real.norm_eq_abs, tx_zero, abs_lt] at ht
    rw [rev_zero]
    constructor <;> linarith
  · have hp := (norm_sp_le _).trans_lt hz
    rw [sp_sub, sp_tx] at hp
    have he := (rad_sub_rad_le (sp z) y).trans (rad_le _)
    have hr := he.trans (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num : √↑(3:ℕ) ≤ 2) hp.le
      (norm_nonneg _) (by norm_num))
    rw [rev_sp]
    linarith only [hr, hy]

private lemma wards [Coord.KillingAPI] (mantle : Mantle r g u v) (w : Cyl.Wards g)
    (cd : ContDiff ℝ 2 (back u).uncurry) (good : Healthy (back u))
    (a b) (h : a + 0.1 ≤ b) :
    Coord.NoHomothety (fun z => mat (gland .e (back u) z)) (audit a b) := by
  obtain ⟨y, hy⟩ : ∃ y : V 3, rad y = 0.099 := by
    obtain ⟨z, hz⟩ := exists_ne (0 : V 3)
    exact ⟨(0.099:ℝ) • dir z, by rw [rad_smul, rad_dir hz]; norm_num⟩
  obtain ⟨c, c1, -, wc⟩ := w.inner (-(a+b)/2) y hy
  have into := (map h hy).mono_left (Metric.ball_subset_ball
    (show 0.00001 / (16*c) ≤ 0.00001 from div_le_self (by norm_num) (by linarith)))
  refine Coord.KillingAPI.transfer wc Metric.isOpen_ball
    (Metric.nonempty_ball.mpr (by positivity)) ?_ convex_audit.isPreconnected
    (fun z hz => mat_isMetricAt (gland_cd _ cd.contDiffAt) (gland_det _ (good _ _ (sub hz))))
    rev into (fun _ _ => (cd_rev.of_le (by decide)).contDiffAt)
    (fun _ _ => det_rev _) one_ne_zero ?_
  · exact (isOpen_Ioo.preimage (continuous_apply _)).inter
      (isOpen_lt continuous_R continuous_const)
  rw [one_smul]
  intro z hz
  have hx : sp z ∈ ki := by simpa only [rev_sp] using sub (into hz)
  refine (Cyl.exp_back .i g z).symm.trans ?_
  rw [← Cyl.gi, mantle.i z hx, ← seam, ← mat_gland, gland_forth, mat_pullMat,
    Coord.pullback, jac_rev_eq]
  rfl

private lemma still {s : Scene} (h : s.Counter u) : Still s u := by
  intro a w T B b z eq
  have le : T - 1 < T := sub_lt_self _ zero_lt_one
  obtain ⟨t, lt, v⟩ := h a w (T - 1)
    (fun _ ht hx => b.2 _ ⟨ht.trans_lt le, hx⟩)
    ⟨B, fun _ ht hx => b.bound _ ⟨ht.trans_lt le, hx⟩⟩
    (fun _ ht hx => z _ (ht.trans_lt le) hx)
    (fun _ ht hx => eq ⟨ht.trans_lt le, hx⟩)
  exact ⟨t, lt.trans le.le, fun _ hx => v _ (le_of_lt hx.1) hx.2⟩

/-! ## Preparing each expansion system -/

variable {θ : Turf} {i e : Ha.Setup} {ξ : Slots ℝ} {obs : Set X}

private abbrev level (θ : Turf) := θ.S * 90 / 100

private structure Room (θ : Turf) : Prop where
  lo : 1000000 ≤ θ.W
  hi : 100 * θ.W ≤ θ.S

private lemma room (h : θ.Valid) : Room θ :=
  ⟨by upar at h.tower, by upar at h.tower⟩

private lemma Room.far (h : Room θ) : (1000000:ℕ∞) ≤ level θ := by
  rcases h with ⟨_, _⟩
  exact_mod_cast (show 1000000 ≤ level θ by unfold level; omega)

private lemma Room.work (h : Room θ) :
    ((20 * θ.W + 500 : ℕ) : ℕ∞) ≤ level θ := by
  rcases h with ⟨_, _⟩
  exact_mod_cast (show 20 * θ.W + 500 ≤ level θ by unfold level; omega)

private lemma Room.work' (h : Room θ) :
    ((20 * θ.W : ℕ) : ℕ∞) ≤ level θ :=
  le_trans (by exact_mod_cast Nat.le_add_right _ 500) h.work

section

variable [ClipAPI] [PanelAPI] [Ha.Entry] [Reactor.API] [Reduced.ReducedAPI]
  [PDE.Ein.Reduction] [PDE.Ein.Evolution] [BarrierAPI] [GeometryAPI]

lemma east (hθ : θ.Valid)
    (f : Fort θ i e ξ r u v (level θ) P)
    (m : Mantle r g u v)
    (ho : e.na = 0 ∨ ∀ z ∈ e.senders, z 0 ≤ 0 → z ∈ obs) :
    Turns .east θ.W (Side.east.pull g) obs := by
  let b : Burner := ⟨.east, v, e, ξ⟩
  have w := room hθ
  have wl := w.lo
  have wh := w.hi
  have st := f.hallE.studio
  have sub {z} (hz : z ∈ b.deck) : sp z ∈ ke r := by
    change -0.001 ≤ R z - 0.125 ∧ _ at hz
    constructor
    · change 0.123 ≤ R z
      linarith only [hz.1]
    · exact hz.2.trans ((by norm_num : (0.192:ℝ) ≤ 0.193).trans st.radius.1)
  obtain ⟨-, fit, vac⟩ := f.clear w.far
  refine Burner.Ready.turns (b := b) (Burner.ready_east rfl (by unfold Burner.high; omega)
    (by unfold Burner.high; omega) ?_ f.armorE.guard (f.hallE.profile.of_le w.work')
    f.hallE.periodic (fun z hz => (m.e z (sub hz)).symm) ?_ f.out_zero ho
    (fun _ hz => fit _ _ (sub hz))) (by omega)
  · exact { st with setup := { st.setup with smooth := st.setup.smooth.of_le w.work' } }
  intro z hz
  have hr := sub (interior_subset hz)
  exact ricci_zero (f.hallE.profile.of_le ((by decide : (2:ℕ∞) ≤ _).trans w.far)).cd
    (st.good _ _ hr) (vac.e z hr)

variable [CounterAPI] [WardAPI] [SiegeAPI] [CovarianceAPI] [Weak.API]
  [Coord.KillingAPI] [Gear.ZephyrAPI]

lemma west (hθ : θ.Valid)
    (f : Fort θ i e ξ r u v (level θ) P)
    (m : Mantle r g u v)
    (ward : Cyl.Wards g)
    (p : Pull i.shrink u P) :
    Turns .west θ.W (Side.west.pull g) obs := by
  have w := room hθ
  have wl := w.lo
  have wh := w.hi
  have hi := f.hallI
  obtain ⟨fit, -, vac⟩ := f.clear w.far
  obtain ⟨_, a, test⟩ :=
    return_test hi w.far f.armorI hθ fit f.west_eq vac.i p
  have profile := profile_back hi.profile
  have periodic := periodic_back hi.periodic
  have good := healthy_back hi.good
  have cd := (profile.of_le ((by decide : (2:ℕ∞) ≤ _).trans w.far)).cd
  have inflow := inflow_back hi.good hi.out
    (Icc_subset_Icc (by norm_num : (0.112:ℝ) ≤ 0.120) le_rfl)
  have vac' (z) (hz : sp z ∈ ki) : weft .e (back u) z = 0 := by
    have hr : sp (rev z) ∈ ki := by simpa
    rw [weft_back (a.cd.of_le (by decide)) (hi.good _ _ hr), vac.i _ hr,
      Matrix.mulVec_zero]
  obtain ⟨ν, hn, hz⟩ := f.armorI.zephyr
  have zr : Gear.Zephyr P ν (met (back u)) ki := by
    have h : met (back u) = Gear.reflected (met u) := by
      funext z
      rw [met_back, ← jac_rev_eq z]
      rfl
    rw [h]
    exact hz.reverse
  obtain ⟨j, right, fit', sol, damped, count⟩ :=
    CounterAPI.prepare (20 * θ.W) (by omega) hθ hz.one
      (profile.of_le (by exact_mod_cast w.work)) periodic good inflow vac' zr hn
      (wards m ward cd good)
  have hk : (3000:ℕ∞) ≤ (20 * θ.W : ℕ) := by
    exact_mod_cast (by omega : 3000 ≤ 20 * θ.W)
  have guard : GuardR θ j (back u) P :=
    guard_back a test (profile.of_le (hk.trans w.work')) vac' right hk fit' sol damped
      (still count) ⟨ν, hn, zr⟩
  let b : Burner := ⟨.west, back u, j, 0⟩
  have sub {z} (hz : z ∈ b.deck) : sp z ∈ ki := by
    change R z ≤ 0.133
    linarith only [show -0.001 ≤ 0.125 - R z from hz.1]
  refine Burner.Ready.turns (b := b) (Burner.ready_west rfl rfl (by unfold Burner.high; omega)
    (by unfold Burner.high; omega) ⟨right, good, inflow⟩ guard (profile.of_le w.work') periodic
    ?_ ?_ (fun _ hz => fit' _ _ (sub hz))) (by omega)
  · intro z hz
    have hr : sp (rev z) ∈ ki := by simpa using sub hz
    change met (back u) z = Coord.pullback rev (Cyl.gi g) z
    rw [met_back, Coord.pullback, jac_rev_eq, m.i _ hr]
    rfl
  · intro z hz
    have hr := sub (interior_subset hz)
    exact ricci_zero cd (good _ _ hr) (vac' z hr)

end

open Stab

/-! ## Forward solves from strict playback stability -/

variable [Ground.RegAPI] [Tracks] [MotionAPI] [StateAPI] [Cusp.Engine] [LawAPI]

lemma pull {s : Take θ} (st : s.Stable) (hr : s.Ready) (hb : s.Basic)
    (hk : s.k = 0) : Pull s.setup.shrink s.u s.P := by
  rw [← hb.shrink]
  refine pull_of_solve fun f per cd early late => ?_
  obtain ⟨u, -, -, ⟨_, iso⟩, ini, eq⟩ := st.force hr hb per
    (fun _ _ _ => (cd.of_le (finite_le _)).contDiffAt) early late
  refine ⟨u, ⟨_, Ground.Iso_of_le iso ?_⟩, ini, fun t => ?_⟩
  · upar at hb.valid.tower
  · simpa [Take.linF, Take.dF, hk] using eq t

open Cal

variable [ClipAPI] [PanelAPI] [Ha.Entry] [Reactor.API] [Reduced.ReducedAPI]
  [PDE.Ein.Reduction] [PDE.Ein.Evolution] [BarrierAPI] [GeometryAPI]
  [CounterAPI] [WardAPI] [SiegeAPI] [CovarianceAPI] [Weak.API]
  [Coord.KillingAPI] [Gear.ZephyrAPI]

variable [SiteCore] [SiteData] [PaletteAPI]

/-! ## Assembly -/

public lemma support [Attach.Setup] [ECore] {e : Env} {s : Show e.θ}
    (deck : Decking e true s) (stable : s.Stable) (ready : s.Ready)
    (ht : Setup.θ = e.θ)
    (hg : Setup.g = s.site.g)
    (hc : Setup.z.crease = e.crease)
    (ward : Cyl.Wards Setup.g)
    {d : ℝ} (hd : 0 < d)
    (h : ∀ z : X, World.rim ≤ R z → ECore.Γ.gap z ≤ d → z ∉ s.east.senders) :
    RollSupport := by
  have hb := deck.duet.play
  have f := deck.outline.fort
  have m := deck.duet.story.mantle
  refine ⟨d, hd, ?_⟩
  rw [hg, ht]
  rw [hg] at ward
  rintro (_|_)
  · exact west hb.valid f m ward (pull stable ready hb.toBasic deck.cues.k)
  apply east hb.valid f m
  cases e' : e.crease
  · right
    intro z hz ht
    refine ⟨rfl, hc.trans e', ht, lt_of_not_ge (fun hi => h z ?_ hi hz)⟩
    have hr := f.hallE.studio.setup.supp (Or.inr hz)
    exact le_trans (by norm_num [World.rim]) hr.1.le
  · exact .inl (deck.cues.hem.laid.sparse e').2.2

variable [Stab.Stage] [Gear.Climate] [Bench] [Scope] [Venue] [Display]
  [CoreSeed] [Stock] [Channel] [Program] [LatchAPI] [TransmissionChannel]
  [Target] [Fork] [Device] [Running] [CPU.Annual] [ELog] [AttachLog]
  [AttachOrigin] [AttachReady] [CoreSeedOK] [EReport] [ESeal]

public theorem calibration : RollOK := by
  constructor
  filter_upwards [TransmissionChannel.later, AttachOrigin.ev, AttachReady.ev,
    CoreSeedOK.turf, EReport.ev, ESeal.ev] with _ t eq rd ht rep stamp
  rw [eq] at rd ⊢
  let : Attach.Setup := ⟨CoreSeed.env.zone, (Venue.site working).shell.p,
    (Venue.site working).shell.g, CoreSeed.env.farm.anchor⟩
  let := era
  let := ELog.base
  let := ELog.issue
  let := ELog.gauge
  let := ELog.core
  let := ELog.pin
  have pos := @Merger.EBase.clearance_pos _ _ _ _ rep.prepared.eBase
  exact support t.bare.deck t.base.stable t.base.ready ht rfl rfl
    (@SetupOK.wards _ _ rd.2.1)
    (mul_pos (by norm_num : (0:ℝ) < 3) pos)
    (fun z hz h => (stamp.quiet z hz h).1)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Roll.Mill.calibration

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Mill
