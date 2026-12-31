module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.LoftCuts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft.LoftCuts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixedPlus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinBoundsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveClip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceChartJets -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEPeriodLimits -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Displacement -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LabUniv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetError -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayAdmOps

-- internal

/-!
# The gain step in the wedge upgrade

Part of [V] H3 / ESlow. We apply spatial gain and raw recovery on
dynamic truncations of the lab domain.
`LoftCuts` provided the bridge to `Gain`, so that for most of the
work here we can reason on the interior of the wedge itself.
Our aim in each case (nonlinear/linear/auxiliary) is to verify
`Prepared` hypotheses and apply the matching bridge theorem.
We don't need to study the cusp itself here: we formulate what
bounds to get on it (`Seam`) in order to start the mechanism.

Main results: in `Loft.Good`, see "Basic estimates" (low bounds and
safety, silence) and the three gain theorems `nonlinear`, `linear`
and `aux`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft

set_option autoImplicit false
noncomputable section
open scoped Accelerate

open Aug Cyl ER Set Filter Topology Wave
variable {c : Source.Config} [rdy : c.Ready] {B : Loft c}

-- begin internal

/-- High-frequency gain index. -/
def kg (c : Source.Config) := c.r + 300

/-- Smaller index for the auxiliary case, with weaker input data. -/
def ka (c : Source.Config) := 35 * c.r / 100

-- end internal

namespace Good
open scoped Source.Config
variable (hb : B.Good)
include hb

-- begin internal

/-! ## Low convergence to station -/

section
variable {x : ℋ (X 4)} {y : X 4}

section
omit rdy

lemma shiftDomain (m : ℋ ℤ) (hx : Ev (x ∈ B.p.domain)) :
    Ev (x + X.cons (m * B.s.L) 0 ∈ B.p.domain) := by
  evt [hx, hb.period, hb.charts, hb.valid] with hx e c v
  rw [← e]
  exact (c.domain_shift v m).mpr hx

lemma normalize (hx : Ev (x ∈ B.p.domain)) :
    ∃ m : ℋ ℤ, ∃ y ∈ Cyl.slab (Icc 0 B.s.L), Cv (x + X.cons (m * B.s.L) 0) y := by
  obtain ⟨m, _, h⟩ := (PeriodCompact.tube hb.station.pos 1).slip_cv (hb.tube_mem hx)
  exact ⟨m, h⟩

end

lemma slotsCV {t : ℋ ℝ} {s : ℝ} (cv : Cv t s) :
    CvJet c.W B.p.slots t B.s.slots s := by
  have le := Nat.cast_le (α := ℕ∞) |>.mpr c.W_mid
  exact CvJet.perturb_pds (.fixed ((hb.station.slots s trivial).lower le) cv)
    (.of_ev (hb.solved.mono fun q => (q.reg.slots _ trivial).lower le))
    (fun w hw => hb.slots _ w (Nat.cast_le.mp hw))

lemma slotPhase (t : ℋ ℝ) : ∃ s : ℝ, CvJet c.W B.p.slots t B.s.slots s := by
  refine time_jet_limit hb.station.pos ?_ (fun _ _ => hb.slotsCV) t
  evt [hb.period, hb.solved] with e p
  rw [← e]
  exact p.periodic.slots

lemma gCV (hx : Ev (x ∈ B.p.domain)) (cv : Cv x y) :
    CvJet c.W B.p.g x B.s.orbit.g y := by
  have le := Nat.cast_le (α := ℕ∞) |>.mpr c.W_mid
  have hy := cv.mem_closed (tube_closed _) (hb.tube_mem hx)
  refine CvJet.perturb_pds (.fixed ((hb.station.inner y hy).lower le) cv) (.of_ev ?_)
    (fun w hw => hb.g x hx w (Nat.cast_le.mp hw))
  evt [hx, hb.solved] with hx s
  exact (s.reg.g_domain _ hx).lower le

lemma gShift {m : ℋ ℤ} (hx : Ev (x ∈ B.p.domain)) (cv : Cv (x + X.cons (m * B.s.L) 0) y) :
    CvJet c.W B.p.g x B.s.orbit.g y :=
  .of_slip (by evt [hb.period, hb.solved] with e p; rw [← e]; exact p.periodic.g)
    (hb.gCV (hb.shiftDomain _ hx) cv)

lemma gPhase (hx : Ev (x ∈ B.p.domain)) :
    ∃ y ∈ Cyl.slab (Icc 0 B.s.L), CvJet c.W B.p.g x B.s.orbit.g y := by
  obtain ⟨m, y, hy, cv⟩ := hb.normalize hx
  exact ⟨y, hy, hb.gShift hx cv⟩

omit rdy in
lemma panel : Panel B.p.par 0 B.p.L 0 B.p.domain := by
  refine ⟨⟨_, hb.par⟩, ?_⟩
  evt [hb.charts, hb.valid, hb.solves] with c v s
  have hs := s.2.1
  exact hs.to_panel v c le_rfl hs.delay_zero

omit rdy in
lemma frozen_period : Ev (Cyl.Periodic B.p.frozen.data B.s.L) := by
  evt [hb.solves, hb.valid, hb.period] with s v p
  rw [← p]
  have e := s.2.1.periodic.rep_link 0 v.pos
  exact congrFun (e.freeze (.of_eq (funext s.1.periodic.g))).data.shift_eq

lemma frozenCV (hx : Ev (x ∈ B.p.domain)) (cv : Cv x y) :
    CvJet ⊤ B.p.frozen.data x B.s.orbit.frozen.data y := by
  -- Fixed-channel convergence
  have pan : Ev (PanelAt B.s.orbit.par 0 B.s.L 0 B.p.domain) := by
    evt [hb.panel.setup, hb.par, hb.period] with a e l
    rwa [← e, ← l]
  refine (PanelAt.cv_freeze (g₀ := B.s.orbit.g) pan (fun z => hb.station.temporal_inner)
    (fun z hz _ cz => (hb.gCV hz cz).lower (by budget c []))
    cv (cv.mem_closed (tube_closed _) (hb.tube_mem hx))).congr ?_ .rfl
  evt [hb.par, hb.period] with e l
  rw [← e, ← l]
  rfl

lemma frozenShift {m : ℋ ℤ} (hx : Ev (x ∈ B.p.domain)) (cv : Cv (x + X.cons (m * B.s.L) 0) y) :
    CvJet ⊤ B.p.frozen.data x B.s.orbit.frozen.data y :=
  .of_slip hb.frozen_period
    (hb.frozenCV (hb.shiftDomain _ hx) cv)

lemma frozenLow (hx : Ev (x ∈ B.p.domain)) : ordinary.Sym ⊤ B.p.frozen.data x 1 1 := by
  obtain ⟨m, y, _, cv⟩ := hb.normalize hx
  exact (hb.frozenShift hx cv).sym

/-! ## Silence at/cold near the axis -/

/-- Clearance from the patch of the fixed reference play. On that
compact set, `ψ` converges; the limiting aligned point isn't on the
axis by placement of the patch. -/
lemma clear_patch (hx : Ev (x ∈ B.s.orbit.par.patch)) :
    ¬ Cv (X.tail (B.p.psi x)) focus := by
  have s := hb.station.host.settings
  have c := hb.station.solves.charts
  obtain ⟨y, hy, cv⟩ := exists_cv_mem s.patch_compact hx
  have hf : X.tail (B.s.orbit.psi y) ≠ focus :=
    (c.inside_iff.mp (s.patch_subset hy)).2.2
  have u := hb.slotsCV (cv.post (continuousAt_apply 0 _))
  have a := (Source.chart_cv u.fst.fst cv (c.pose_valid _)).2
  exact fun h => hf (tendsto_nhds_unique a.xtail.val h)

lemma silence {z : ℋ (X 4)} (hz : Cv (X.tail z) focus) :
    Ev (B.p.law.Mist (B.p.phi z)) := by
  have avoid : Ev (∀ n : ℤ, B.p.phi z + X.cons (n * B.p.L) 0 ∉ B.s.orbit.par.patch) := by
    refine Ev.forall_iff.mpr fun n => Ev.not_iff.mpr fun h => hb.clear_patch h (hz.congr_ev ?_)
    evt [hb.charts] with c
    rw [c.psi_shift, c.psi_phi, X.tail_add, X.tail_cons, add_zero]
  have s := hb.station.host.settings
  evt [avoid, hb.par] with a p
  rw [Stage.law, p]
  exact s.delay_zero.on_patch.mist_repeated s.noScale a

end

-- end internal

/-! ## Basic estimates -/

public theorem slotLimit (t : ℋ ℝ) :
    ∃ z : Source.Slots c, Cv (B.p.slots t) z ∧ z.pose.Valid := /-impl-/ by
  obtain ⟨s, hs⟩ := hb.slotPhase t
  exact ⟨_, hs.val, hb.station.frame_valid s⟩

public theorem gLimit {x : ℋ (X 4)} (hx : Ev (x ∈ B.p.domain)) :
    ∃ z, Cv (B.p.g x) z ∧ Temporal (unpack z) := /-impl-/ by
  obtain ⟨y, hy, cv⟩ := hb.gPhase hx
  exact ⟨_, cv.val, hb.station.temporal_inner hy.1⟩

-- begin internal

private lemma adm {x : ℋ (X 4)} (hx : Ev (x ∈ B.p.domain)) : B.G.Adm (B.p.tensor x) := by
  obtain ⟨_, cv, t⟩ := hb.gLimit hx
  exact (cv.post continuous_unpack.continuousAt).adm t (Ev.all (unpack_symm _))

lemma pose_safe {G : Gauge} (t : ℋ ℝ) : G.Safe {z | Source.Pose.Valid z} (B.p.pose t) := by
  obtain ⟨z, cv, hz⟩ := hb.slotLimit t
  exact (cv.post continuousAt_fst.fst).safe (Source.Pose.isOpen_valid.mem_nhds hz)

-- end internal

public theorem pose (t : ℋ ℝ) : ordinary.Safe {z | Source.Pose.Valid z} (B.p.pose t) := /-impl-/
  hb.pose_safe t

public theorem temporal {x : ℋ (X 4)} (hx : Ev (x ∈ B.p.domain)) :
    ordinary.Safe {z | Temporal (unpack z)} (B.p.g x) := /-impl-/ by
  obtain ⟨z, cv, hz⟩ := hb.gLimit hx
  exact cv.safe (temporal_eventually hz)

public theorem slots_low (t : ℋ ℝ) : ordinary.Sym c.W B.p.slots t 1 1 := /-impl-/ by
  obtain ⟨_, hs⟩ := hb.slotPhase t
  exact hs.sym

public theorem g_low {x : ℋ (X 4)} (hx : Ev (x ∈ B.p.domain)) :
    ordinary.Sym c.W B.p.g x 1 1 := /-impl-/ by
  obtain ⟨_, _, cv⟩ := hb.gPhase hx
  exact cv.sym

omit rdy in
public theorem settings {x : ℋ (X 4)} (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym ⊤ B.p.par.base.data x 1 1 := /-impl-/
  hb.panel.base hx

public theorem safe_slots (t : ℋ ℝ) :
    ordinary.Safe {z : Source.Slots c | z.Valid} (B.p.slots t) := /-impl-/ by
  obtain ⟨z, cv, hz⟩ := hb.slotLimit t
  exact cv.safe ((Source.Pose.isOpen_valid.preimage continuous_fst.fst).mem_nhds hz)

/-- Near the axis, decoupling of FIR feedback. -/
public theorem quiet {y : ℋ (X 4)} (hy : Cv (X.tail y) focus) :
    Ev (∀ᶠ x in 𝓝 (B.p.phi y),
      B.p.frozen.data x = B.p.par.base.data x ∧
      B.p.law.F B.p.g x = B.p.par.base.F B.p.g x ∧
      (∀ h, B.p.law.linF B.p.g h x = B.p.par.base.linF B.p.g h x) ∧
      (∀ h, B.p.law.cF B.p.g h x = B.p.par.base.cF B.p.g h x)) := /-impl-/ by
  exact (hb.silence hy).mono fun e =>
    e.ev.mono fun _ h => ⟨h.data _, h.F _, h.linF _, h.cF _⟩

variable {I : ℋ (Set ℝ)} {w : ℋ (ℝ → ℝ)} {R : ℋ ℝ}

-- begin internal

open HFMax
section
open scoped Dominance

variable {x : ℋ (X 4)} {y : X 4}

/-! ## Rated coefficients from tracking a periodic reference -/

omit rdy in
lemma tracks {ι : Type} [Fintype ι] {A : ℋ (LinearEq ι)} {L : LinearEq ι}
    (shift : ∀ (x : ℋ (X 4)), Ev (x ∈ B.p.domain) →
      ∀ (m : ℋ ℤ) y, Cv (x + X.cons (m * B.s.L) 0) y → CvJet 100 A x L y) :
    Tracks B.p.domain A L := by
  intro τ
  obtain ⟨m, r, cm⟩ := slip_window hb.station.pos τ
  exact ⟨r, fun x y hx cv => shift x hx m y (cm x y cv)⟩

/-! ## Transport through all high orders -/

/-- Ask for sharper and sharper upper frequency bounds as order grows. -/
lemma optic {j : ℝ} (hj : 1 ≤ j) :
    (B.s.orbit.frozen).Optic B.s.orbit.g B.s.L (-1) (-B.b.κ - 0.02 * B.b.κ ^ 2)
      (-B.b.κ + B.b.κ/j) := by
  have zero : 0 < j := zero_lt_one.trans_le hj
  exact { hb.station.bg.red.toOptic with
    freq := hb.station.geo.toStationOpt.freq (by budget c [])
      (lt_add_of_pos_right _ (div_pos hb.pos zero))
    high := by
      have le : B.b.κ / j ≤ B.b.κ := div_le_self hb.pos.le hj
      linarith only [le] }

omit rdy in
lemma factor {j : ℝ} (hj : 1 ≤ j) :
    (j-1/2)*(-B.b.κ + B.b.κ/j) ≤ (2-j)*B.b.κ := by
  have e := mul_div_cancel₀ B.b.κ (zero_lt_one.trans_le hj).ne'
  have p := div_pos hb.pos (zero_lt_one.trans_le hj)
  linarith only [hb.pos, p, e]

lemma settingsShift {m : ℋ ℤ} (hx : Ev (x ∈ B.p.domain)) (cv : Cv (x + X.cons (m * B.s.L) 0) y) :
    Temporal (unpack (B.s.orbit.g y)) ∧
    CvJet 100 (B.p.frozen.input B.p.g) x (B.s.orbit.frozen.input B.s.orbit.g) y :=
  ⟨hb.station.temporal_inner (cv.mem_closed (tube_closed _) (hb.tube_mem (hb.shiftDomain m hx))),
    Frozen.input_cvJet ((hb.gShift hx cv).lower (by budget c []))
      ((hb.frozenShift hx cv).lower le_top)⟩

lemma ratedE : B.Rated (kg c) (k c) (B.p.frozen.eWave B.p.g) := by
  have : 10^5 ≤ c.r := by budget c []
  refine ⟨by unfold kg; omega, by unfold kg k; omega,
    Ev.all (fun _ => rfl), B.s.orbit.frozen.eWave B.s.orbit.g, fun _ => rfl, hb.tracks ?_, ?_⟩
  · intro x hx m y cv
    obtain ⟨t, f⟩ := hb.settingsShift hx cv
    exact f.smooth ((Inp.eCoeff_cAt (j := B.s.orbit.frozen.input B.s.orbit.g y) t).lower le_top)
  · intro j hj
    have jp : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have o := hb.optic jp
    refine (o.e_rate o.e_like (show (1 : ℝ)/2 < j by linarith only [jp])).mono ?_
    have s : 1 / B.b.κ - c.r < 1/10 := (abs_lt.mp hb.station.bg.red.window).2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hb.pos] at s
    unfold kg
    push_cast
    linarith only [s, hb.factor jp, hb.pos]

lemma ratedC : B.Rated (ka c) (ka c) (B.p.frozen.cWave B.p.g) := by
  refine ⟨by budget c [] [ka], ⟨Nat.mul_le_mul_right _ (by decide), le_rfl⟩,
    Ev.all (fun _ => rfl), B.s.orbit.frozen.cWave B.s.orbit.g, fun _ => rfl, hb.tracks ?_, ?_⟩
  · intro x hx m y cv
    obtain ⟨t, f⟩ := hb.settingsShift hx cv
    exact f.smooth ((Inp.cCoeff_cAt (j := B.s.orbit.frozen.input B.s.orbit.g y) t).lower le_top)
  · intro j hj
    have jp : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have o := hb.optic jp
    refine (o.c_rate o.c_like (show (1 : ℝ)/2 < j by linarith only [jp])).mono ?_
    linarith only [hb.factor jp, hb.pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) (ka c)) hb.pos.le]

/-! ## Nonlinear base -/

omit rdy in
lemma tailPhase (hx : Ev (x ∈ B.p.domain)) : ∃ z, Cv (X.tail x) z := by
  obtain ⟨m, y, _, cv⟩ := hb.normalize hx
  exact ⟨X.tail y, by simpa using cv.post X.continuous_tail.continuousAt⟩

omit hb in
lemma ten : 10 ≤ (c.W : ℕ∞) := by budget c []

omit hb in
lemma one_low : 1 ≤ (c.W : ℕ∞) := le_trans (by decide) ten

private lemma pre (hx : B.Inside I x) : DataJet.Warm B.G B.p x where
  slots := ((hb.slots_low _).lower one_low).of_ordinary
  limited := by obtain ⟨_, h⟩ := hb.tailPhase hx.domain; exact h.dom
  safe := hb.slotLimit _
  charts := hb.charts.mono fun ch => ch.lower (by budget c [])
  reg := ((hb.g_low hx.domain).lower c.two_W).uc.ev_nat

omit hb rdy in
lemma slack : (kg c : ℕ∞) + 100 + 10 ≤ workHi c := by
  norm_cast; unfold kg workHi; omega

omit rdy in
lemma expensive (hw : B.Prices I R w) (hx : B.Inside I x) :
    B.G.Dom (1 : ℋ ℝ) (B.cost R x) := by dominance only [hb.large hw hx]

lemma nonlinear_prepared (hp : B.Seam univ 1 B.p.cusp) :
    B.Prepared univ 1 1 (kg c) (k c) (B.p.frozen.eWave B.p.g) B.p.g 0 where
  good := hb
  prices := hb.unit
  rated := hb.ratedE
  smooth x hx := ((hb.g_low (hx.mono fun m => ((Play.Charts.lab _).mp m).1)).lower ten).uc.ev_nat
  source _ _ := .zero
  split := by
    refine ⟨B.p.rupture, fun x hx => ?_⟩
    have h := hb.pre hx
    have lo := h.rupture .refl (hp.low _ (hb.align hx))
    exact ⟨lo, h.rupture (hb.expensive hb.unit hx) (hp.high _ (hb.align hx)),
      h.splice (hb.snap _) (hx.mono (·.1)) slack h.reg lo.reg⟩

omit rdy hb in
lemma compare (hw : B.Prices I R w) :
    B.G.Dom (B.cost 1 x) (B.cost R x) := by
  unfold cost
  dominance only [hw.R]

omit rdy in
lemma inverse (x : ℋ (X 4)) : Ev (B.p.phi (B.p.psi x) = x) :=
  hb.charts.mono fun c => c.phi_psi _

omit rdy in
/-- The FIR range read by the channels stays in the time window,
at controlled magnitude. -/
lemma reading (hw : B.Prices I R w) (hx : B.Inside I x) {y : ℋ (X 4)}
    (hy : Ev (y ∈ scan 0 B.p.L 0 B.p.domain x)) :
    Ev (y ∈ B.p.lab I) ∧ B.G.Dom (w (y 0)) (w (x 0)) := by
  have l : Ev (x 0 - y 0 ∈ Icc 0 B.s.L) := by
    evt [hy, hb.valid, hb.period] with hy v e
    rw [← e]
    obtain ⟨a, b⟩ := hy.2
    have p := (shiftBlock_back 0 x v.pos).2
    constructor <;> linarith only [a, b, p]
  refine ⟨?_, hw.envelope.short _ _ hx.time l⟩
  evt [hy, l, hw.past, hx.time] with hy l p t
  exact (Play.Charts.lab _).mpr ⟨hy.1, p.lower (sub_nonneg.mp l.1) t⟩

omit hb in
lemma enough : (ka c : ℕ∞)+100+1 ≤ (40*c.r/100 : ℕ) ∧
    10 ≤ ((40*c.r/100 : ℕ) : ℕ∞) ∧ (ka c : ℕ∞) ≤ k c := by
  budget c [] [ka, k]

end

/-! ## Coefficient estimates for both linear cases -/

section
variable (fr : B.Fresh)
include fr

section
open scoped EvRW
variable {x : ℋ (X 4)} (hw : B.Prices I R w)

omit rdy in
lemma freshLow (hx : B.Inside I x) :
    B.G.Sym (k c+2) B.p.g x 1 1 := by
  have f := fr.low _ (hb.align hx.univ)
  evrw [hb.inverse x] at f
  exact f.lower (by norm_cast; omega)

include hw in
omit rdy in
lemma freshHigh (hx : B.Inside I x) (v : List (Fin 4)) (len : v.length ≤ 10) :
    B.G.Sym ⊤ (pds v B.p.g) x (fun _ => B.cost R x) 1 := by
  have f := fr.high _ (hb.align hx.univ) v len
  evrw [hb.inverse x] at f
  exact f.cost_iso (compare hw)

lemma coeff_low (hx : B.Inside I x) :
    B.G.Sym (k c) (B.p.frozen.input B.p.g) x 1 1 :=
  Frozen.input_sym (hb.freshLow fr hx) ((hb.frozenLow hx.domain).lower le_top).of_ordinary

include hw in
lemma coeff_high (hx : B.Inside I x) :
    B.G.Sym ⊤ (B.p.frozen.input B.p.g) x (fun _ => B.cost R x) 1 := by
  have f := hb.freshHigh fr hw hx
  exact Frozen.input_sym4 (f [] (by simp)) (.pi fun i => f [i] (by simp))
    (.pi fun i => .pi fun j => f [i, j] (by simp))
    ((hb.frozenLow hx.domain).of_ordinary.cost_iso (hb.expensive hw hx))

/-! ## Undoing the alignment -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

include hw in
/-- Undo chart on the input force to get lab crude estimates. -/
lemma undo {f : ℋ (X 4 → E)} (hf : B.Input I R w (f ∘ B.p.phi)) : B.Crude I R w f := by
  intro x hx
  have h := hf _ (hb.align hx)
  simp only [Play.psi_time] at h
  change B.G.Sym ⊤ _ _ (fun _ => B.cost R x) _ at h
  have psi : B.G.Drift ⊤ B.p.psi x 1 1 :=
    (Source.chart_drift (fr.slots _).fst.fst (hb.pose_safe _)).2
  refine (h.comp (psi.raise_unit (hb.expensive hw hx)).fits_inv).congr ?_
  exact hb.charts.mono fun c => Eventually.of_forall fun y => congrArg _ (c.phi_psi y).symm

end

/-! ## Linearized case -/

section
variable (hw : B.Prices I R w)
variable {u : ℋ (Feed ℝ)} {v : ℋ (Run c ℝ)} (hl : B.Line I w u v)

include hl hw

/-- Charge variation of settings (the extra term in switching
to the local wave equation) to the input forcing budget. -/
private lemma correction :
    B.Crude I R w (B.p.frozen.varF B.p.g (B.p.law.varFreeze B.p.g v.g) 0) := by
  intro x hx
  refine Frozen.varF_sym (hb.coeff_high fr hw hx) (hb.adm hx.domain)
    ((Frozen.input_sym .zero ?_).cost_iso (hb.expensive hw hx))
  refine hb.panel.varFreeze (fun y hy => ?_) (fun y hy => ?_)
  · have d := hy.mono (·.1)
    exact ⟨((hb.g_low d).lower one_low).of_ordinary, (hb.adm d).temporal, (hb.adm d).size⟩
  · obtain ⟨d, p⟩ := hb.reading hw hx hy
    exact ((hl.g y d).lower one_low).mono p

variable (hf : B.Input I R w (u.force ∘ B.p.phi))
  (hc : B.Seam I w (B.p.linCusp u v))

include hf hc

private lemma linear_prepared :
    B.Prepared I R w (kg c) (k c) (B.p.frozen.eWave B.p.g) v.g
      (u.force - B.p.frozen.varF B.p.g (B.p.law.varFreeze B.p.g v.g) 0) where
  good := hb
  prices := hw
  rated := hb.ratedE
  smooth x hx := ((hl.g _ hx).lower ten).uc.ev_nat
  source x hx := (hb.undo fr hw hf x hx).sub (hb.correction fr hw hl x hx)
  split := by
    refine ⟨B.p.linRupture u v, fun x hx => ?_⟩
    have L : DataJet.LinWarm B.G B.p x v (w (x 0)) :=
      ⟨hb.pre hx, (hl.slots _ hx.time).lower one_low, ((hl.g _ hx.lab).lower c.two_W).uc.ev_nat⟩
    have lo := hc.low _ (hb.align hx)
    have hi := hc.high _ (hb.align hx)
    simp only [Play.psi_time] at lo hi
    have f := hb.freshLow fr hx
    rw [show (2 : ℕ∞) = 1+1 from rfl, ← add_assoc] at f
    have a := L.rupture .refl lo fun i => .of_sym (sym_pd_unit f i)
    refine ⟨a, L.rupture (hb.expensive hw hx) (hi.cost (compare hw)) ?_,
      L.splice (hl.snap _ hx.time) (hx.mono (·.1)) slack L.dreg a.reg⟩
    intro i
    have h := hb.freshHigh fr hw hx
    have h' := h [i] (by simp)
    exact ⟨DataJet.slice_sym h', fun j => DataJet.slice_sym (h [j, i] (by simp)),
      h'.uc.ev_one le_top⟩

end

/-! ## Auxiliary vector case -/

variable (hw : B.Prices univ R w) {h : ℋ VecF} (hh : B.Aux w h)
  (hf : B.Input univ R w (B.p.law.cF B.p.g h ∘ B.p.phi))

include hw hh hf

/-- Charge the constraint-feedback forcing to input budget. -/
private lemma correctionC : B.Crude univ R w (B.p.frozen.cF B.p.g h) := by
  intro x hx
  have ic := hb.panel.ic fun y hy =>
    (hh y (hy.mono (·.1))).val.trans (hb.reading hw hx hy).2
  have a := hb.coeff_high fr hw hx
  have t := hb.adm hx.domain
  have p := hb.expensive hw hx
  have g : B.G.Sym ⊤ B.p.g x (fun _ => B.cost R x) 1 := .pi fun i => a.apply (.g i)
  have d := Frozen.div_sym (s := B.p.frozen) g t
    (.pi fun i => .pi fun j => a.apply (.p i j)) (.pi fun i => a.apply (.data (.a i)))
    (ic.cost_iso p)
    ((Frozen.sym_grad (ic.lower le_top)).cost_iso p)
  have e := ((Gauge.Sym.const (.const (2 : ℝ))).mul (Frozen.normalizer_sym g t)).smul d
  simp only [one_mul] at e
  refine ((hb.undo fr hw hf x hx).add e).congr (Ev.all (Eventually.of_forall fun _ => ?_))
  exact (sub_add_cancel ..).symm

private lemma aux_prepared : B.Prepared univ R w (ka c) (ka c)
    (B.p.frozen.cWave B.p.g) h (B.p.frozen.cF B.p.g h) where
  good := hb
  prices := hw
  rated := hb.ratedC
  smooth x hx := ((hh x (hx.mono fun h => ((Play.Charts.lab _).mp h).1)).lower enough.2.1).uc.ev_nat
  source := hb.correctionC fr hw hh hf
  split := by
    refine ⟨0, fun x hx => ⟨.zero, .zero, ?_⟩⟩
    simp only [sub_zero]
    exact .of_sym ((hh x hx.domain).lower enough.1)

end

-- end internal

/-! ## Main gain results -/

/-- Gain for the base metric itself. For nonlinear gain we use
one fixed quasilinear wave symbol, smooth by clipping, and check
it gives the correct linearized coefficients and acceleration
(inside the clipping range). -/
public theorem nonlinear (hp : B.Seam univ 1 B.p.cusp) :
    B.Warm univ 1 1 B.p.g := /-impl-/ by
  have cmp : IsCompact (B.s.orbit.g '' Cyl.slab (Icc 0 B.s.L)) :=
    (slab_compact isCompact_Icc).image_of_continuousOn
      (fun y hy => (hb.station.inner y hy.1).continuousAt.continuousWithinAt)
  obtain ⟨Q, nice, _, U, o, m, agree⟩ :=
    exists_clip cmp (by rintro _ ⟨y, hy, rfl⟩; exact hb.station.temporal_inner hy.1)
  refine (hb.nonlinear_prepared hp).nonlinear (d := B.p.frozen) nice
    (fun x hx => ((hb.frozenLow hx.domain).lower le_top).of_ordinary)
    (fun x hx => (hb.frozenLow hx.domain).of_ordinary.cost_iso (hb.expensive hb.unit hx)) ?_
  intro x hx
  refine ⟨hb.gLimit hx.domain, ?_⟩
  obtain ⟨y, hy, cv⟩ := hb.gPhase hx.domain
  evt [cv.val.ev (o.mem_nhds (m ⟨y, hy, rfl⟩)), hb.solves, hx.lab, (hb.pre hx).reg]
    with u s hx reg
  have e : B.p.frozen.F B.p.g x = 0 := (s.1.sol.wave hx).trans (congrFun s.2.2.2 x)
  have t : Temporal (unpack (B.p.g x)) := s.1.sol.ok.temporal _ hx
  let z := Wave.slots B.p.g (pd 0 B.p.g) x
  have ag := agree (B.p.frozen.data x) (Slot.lower z none) u
  refine ⟨e, ?_, (B.p.frozen.linear_eq t reg).symm.trans ag.coeff.symm⟩
  rw [B.p.frozen.F_eq_acc t reg, sub_eq_zero] at e
  rw [Pi.zero_apply, add_zero, e]
  simp only [QSym.acc, ← QSym.rhs_slots]
  exact ag.rhs.symm

/-- Gain for the linearized metric, after a regularity
upgrade of the base metric (`Fresh`). -/
public theorem linear (hb' : B.Fresh) (hw : B.Prices I R w)
    {u : ℋ (Feed ℝ)} {x : ℋ (Run c ℝ)} (hl : B.Line I w u x)
    (hf : B.Input I R w (u.force ∘ B.p.phi))
    (hc : B.Seam I w (B.p.linCusp u x)) :
    B.Warm I R w x.g := /-impl-/ by
  have p := hb.linear_prepared hb' hw hl hf hc
  refine p.linear ?_ ?_ ?_ <;> intro z hx <;> have t := hb.adm hx.domain
  · exact (Inp.eCoeff_twin (hb.coeff_low hb' hx).twin t t).left
  · exact (Inp.eCoeff_twin (hb.coeff_high hb' hw hx).twin t t).left
  evt [t.temporal, hl.lin, hx.lab, p.base hx] with t l hx b
  have e : B.p.law.linF B.p.g x.g z = u.force z := l.wave hx
  rw [Law.linF, Frozen.varF_lin] at e
  rw [Pi.sub_apply, add_comm]
  apply (sub_eq_iff_eq_add.mp _)
  erw [← B.p.frozen.linF_eq_acc (g := B.p.g) t b]
  exact eq_sub_iff_add_eq.mpr e

/-- Gain for the auxiliary vector wave. -/
public theorem aux (hb' : B.Fresh) (hw : B.Prices univ R w)
    {h : ℋ VecF} (hh : B.Aux w h)
    (hf : B.Input univ R w (B.p.law.cF B.p.g h ∘ B.p.phi)) :
    B.Warm univ R w h := /-impl-/ by
  have p := hb.aux_prepared hb' hw hh hf
  refine p.linear ?_ ?_ ?_ <;> intro x hx <;> have t := hb.adm hx.domain
  · exact (Inp.cCoeff_twin (hb.coeff_low hb' hx).twin t t).left.lower enough.2.2
  · exact (Inp.cCoeff_twin (hb.coeff_high hb' hw hx).twin t t).left
  evt [t.temporal, p.base hx] with t b
  rw [B.p.frozen.cF_eq_acc (g := B.p.g) t b, add_sub_cancel]

end Good

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Loft
