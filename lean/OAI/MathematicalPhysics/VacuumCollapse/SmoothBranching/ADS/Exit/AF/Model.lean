module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF.Bend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.CoastArc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# Full AF models

ADc1, ADd. The full model keeps the entire box domain. To pass from
the given box to that model, use the canonical vacuum bridge: no split
is needed. The second half here identifies the calibration in the
retarded-time definition of news. We match its ODE by using both
a lifted-ray relation and its derivative, and the Cartan Hessian
formula. The retarded range is precisely given by the calibration
geometry (coast) of the model.

Results in `AF`:

* Starting with a past, window, or fold box: `Start.portrait`.
  In particular the full model is valid.
* Pointwise at finite retarded time in the allowed range, with
  tick-label data: `Portrait.one`. Through a neighborhood:
  `Portrait.synced`.
* Equivalence of run conditions (`Portrait.runs_iff`); coverage;
  endpoint range.
* Velocity in retarded time.

The angular gauge, and news itself, are treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions

/-! ## The full model -/

def full (b : Box) (Q : Bool) : Model where
  f := Rig.unsplit (CEFE.makeVac b.c)
  sl := sleeve b
  quiet := Q
  K := b.K
  v := b.v
  R := 10 * b.R
  w := if Q then fun _ => 1 else b.w

variable {b : Box} {Q : Bool} {p q : V 4} {x : V 3} {k n : ℕ∞ω}
  {d : Data} {sec : sph 2 → ℝ}

lemma full_Ω (b : Box) (Q : Bool) : (full b Q).f.Ω = b.c.Ω :=
  funext fun p => CEFE.make_Ω b.c (fun x => sliceCoframe (b.c.g x)) 0 p

lemma full_true (b : Box) : (full b true).w = fun _ => 1 := rfl
lemma full_false (b : Box) : (full b false).w = b.w := rfl

structure Portrait (b : Box) (Q : Bool) (k : ℕ∞ω) : Prop where
  model : (full b Q).Valid k
  floor : 32 ≤ k
  large : Large b
  aligned : Quiet.Aligned 1 b.R b.c
  metric {p : V 4} : p ∈ b.K → (full b Q).f.g =ᶠ[𝓝 p] b.c.g
  inner {x : V 3} : tx 0 x ∈ b.K → rad x ≤ b.R → b.c.Ω (tx 0 x) = 1
  annulus {x : V 3} : rad x ∈ Icc b.R (10 * b.R) →
    tx 0 x ∈ b.K ∧ 0 < (full b Q).w (tx 0 x)
  factor {x : V 3} : x ≠ 0 → (sleeve b).factor ((sleeve b).rim x) = b.R⁻¹

/-! First collect the box hypotheses we use. -/

structure Start (b : Box) (Q : Bool) (k : ℕ∞ω) (d : Data) : Prop where
  floor : 32 ≤ k
  high : k ≤ ∞
  leg : Quiet.Leg (k + 2) 1 b.R d b.c b.K
  aligned : Quiet.Aligned 1 b.R b.c
  compact : IsCompact b.K
  local_iff {p : V 4} : p ∈ b.K → ¬(full b Q).Tip p →
    ∀ᶠ q in 𝓝 p, q ∈ b.K ↔ 0 ≤ q 0 ∧ 0 ≤ b.c.Ω q ∧ 0 ≤ (full b Q).w q
  scri {p : V 4} : p ∈ b.K → ¬(full b Q).Tip p → b.c.Ω p = 0 →
    Quiet.Outflow b.c b.c.Ω p
  past : Q = true → Quiet.PastShape b.c b.K b.v
  gap : Q = false → ∀ p ∈ b.K, 0 < b.w p → ∃ r > 0, ∀ᶠ q in 𝓝 p, r < b.w q
  boundary : Q = false → ∀ p ∈ b.K, b.w p = 0 →
    let v := Coord.gradUp b.c.g b.w p
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ k b.w q) ∧
    (0 < v 0 ∧ bil (b.c.g p) v v ≤ 0) ∧
    (b.c.Ω p = 0 → 0 < p 0 ∧ bil (b.c.g p) (Coord.gradUp b.c.g b.c.Ω p) v < 0)
  annulus {x : V 3} : rad x ∈ Icc b.R (10 * b.R) →
    tx 0 x ∈ b.K ∧ 0 < (full b Q).w (tx 0 x)

lemma gap_of_cont {w : V 4 → ℝ} (hp : 0 < w p) (hc : ContinuousAt w p) :
    ∃ r > 0, ∀ᶠ q in 𝓝 p, r < w q :=
  let ⟨r, hr, hr'⟩ := exists_between hp
  ⟨r, hr, hc.eventually (lt_mem_nhds hr')⟩

lemma startPast (h : b.Past d) :
    Start b true ∞ (fun x => (d.h x, -d.k x)) where
  floor := by decide
  high := le_rfl
  leg := h.1.toLeg
  aligned := h.2
  compact := h.1.compact
  local_iff hp hv := by
    filter_upwards [h.1.local_iff hp (fun e => hv ⟨rfl, e⟩)] with q he
    simpa only [full_true, zero_le_one, and_true] using he
  scri hp hv := h.1.scri hp (fun e => hv ⟨rfl, e⟩)
  past _ := h.1.toPastShape
  gap := by simp
  boundary := by simp
  annulus hx := ⟨h.1.bottom.mpr hx.2, zero_lt_one⟩

lemma startWindow (h : b.Future d) :
    Start b false ∞ d := by
  obtain ⟨leg, aligned, hw⟩ := h
  refine ⟨by decide, le_rfl, leg, aligned, hw.compact,
    fun hp _ => hw.local_iff hp, fun hp _ => hw.scri hp, by simp, ?_, ?_, ?_⟩
  · intro _ p hp hpos
    exact gap_of_cont hpos (hw.smooth hp).self_of_nhds.continuousAt
  · intro _ p hp e
    obtain ⟨ht, hpos, hn⟩ := hw.top hp e
    refine ⟨hw.smooth hp, ⟨hpos, hn.le⟩, fun hs => ⟨ht, ?_⟩⟩
    have sl := (leg.vacuum hp).self_of_nhds.sliced.self_of_nhds
    obtain ⟨hu, hu'⟩ := hw.scri hp hs
    refine sl.good.bil_causal_time (sl.causal_iff.mpr ⟨hu'.le, hu.le⟩)
      (sl.good.time_of_causal (sl.causal_iff.mpr ⟨hn.le, hpos.le⟩) hn) ?_
    intro he
    rw [he] at hu
    exact lt_irrefl _ hu
  · intro x hx
    have hp := hw.bottom.mpr hx.2
    refine ⟨hp, lt_of_le_of_ne
      ((hw.local_iff hp).self_of_nhds.mp hp).2.2 ?_⟩
    intro e
    exact lt_irrefl _ (hw.top hp e.symm).1

lemma startFold (h : b.Fold n d sec) (floor : 32 ≤ k) (high : k ≤ ∞)
    (cost : k + 2 ≤ n) : Start b false k d := by
  have leg : Quiet.Leg (k + 2) 1 b.R d b.c b.K := { h.leg with
    vacuum := fun hp => (h.leg.vacuum hp).mono (fun _ hc => hc.of_le cost) }
  refine ⟨floor, high, leg, h.aligned, h.shape.compact,
    fun hp _ => h.shape.local_iff hp, fun hp _ => h.shape.scri hp, by simp, ?_, ?_, ?_⟩
  · intro _ p hp hpos
    rcases le_or_gt (b.w p) b.a with hu | hu
    · exact gap_of_cont hpos (h.shape.optical hp hu).self_of_nhds.1.continuousAt
    · exact ⟨_, h.a_pos, h.shape.outside hp hu⟩
  · intro _ p hp e
    have le := le_of_eq_of_le e h.a_pos.le
    have hw := h.shape.optical hp le
    obtain ⟨hu, hu'⟩ := hw.self_of_nhds.2
    exact ⟨hw.mono (fun _ hv => hv.1.of_le (le_self_add.trans cost)),
      ⟨hu, hu'.le⟩, h.shape.transverse hp le⟩
  · intro x hx
    have hl : Large b := leg.radius
    have hn := rad_pos_iff.mp (hl.pos.trans_le hx.1)
    let θ : sph 2 := ⟨dir x, by rw [← rad_sq, rad_dir hn, one_pow]⟩
    have a := (h.bottom θ (rad_nonneg x)).mpr ⟨(h.sec_size θ).2.le.trans hx.1, hx.2⟩
    rw [show rad x • θ.1 = x from rad_smul_dir x] at a
    exact ⟨a.1, h.a_pos.trans_le a.2⟩

/-! ## Full model validity -/

namespace Start
variable (h : Start b Q k d)
include h

lemma large : Large b := h.leg.radius

lemma inner (hx : tx 0 x ∈ b.K) (hr : rad x ≤ b.R) : b.c.Ω (tx 0 x) = 1 :=
  (h.leg.inner hx hr).self_of_nhds.1

lemma Ω_nonneg (hp : p ∈ b.K) : 0 ≤ b.c.Ω p := by
  by_cases ht : (full b Q).Tip p
  · rw [show p = b.v from ht.2, (h.past ht.1).Ω_zero]
  exact ((h.local_iff hp ht).self_of_nhds.mp hp).2.1

section
variable [Quiet.EdgeAPI]

lemma zero_iff (hx : tx 0 x ∈ b.K) : b.c.Ω (tx 0 x) = 0 ↔ rad x = 10 * b.R := by
  rcases lt_or_ge (rad x) b.R with hu | hu
  · rw [h.inner hx hu.le]
    exact iff_of_false one_ne_zero (hu.trans h.large.ten).ne
  · rw [(h.leg.outer hx hu).self_of_nhds.1]
    exact Quiet.EdgeAPI.zero_bottom h.leg.radius (h.large.outer hu)

lemma bottom (hx : tx 0 x ∈ b.K) : rad x ≤ 10 * b.R := by
  rcases (h.Ω_nonneg hx).eq_or_lt with he | hp
  · exact ((h.zero_iff hx).mp he.symm).le
  rcases lt_or_ge (rad x) b.R with hu | hu
  · exact (hu.trans h.large.ten).le
  rw [(h.leg.outer hx hu).self_of_nhds.1] at hp
  exact ((Quiet.EdgeAPI.pos_bottom h.leg.radius (h.large.outer hu)).mp hp).le

lemma rim :
    tx 0 x ∈ b.K ∧ (full b Q).f.Ω (tx 0 x) = 0 ↔ rad x = 10 * b.R := by
  rw [full_Ω]
  refine ⟨fun ⟨hx, he⟩ => (h.zero_iff hx).mp he, fun hr => ?_⟩
  have hx := (h.annulus ⟨h.large.ten.le.trans hr.ge, hr.le⟩).1
  exact ⟨hx, (h.zero_iff hx).mpr hr⟩

end

variable [CEFE.BridgeAPI]

lemma field (hp : p ∈ b.K) :
    ∀ᶠ q in 𝓝 p, (full b Q).f.Exact k q ∧ (full b Q).f.g q = b.c.g q := by
  filter_upwards [h.leg.vacuum hp] with q hq
  have low : 4 ≤ k + 2 := le_trans (by decide : (4 : ℕ∞ω) ≤ 32) (h.floor.trans le_self_add)
  obtain ⟨hm, he⟩ := CEFE.makeVac_of_vacuum (hq.of_le low)
  have eg : (full b Q).f.g q = b.c.g q := hm.metric
  have cd : ContDiffAt ℝ k (CEFE.makeVac b.c) q :=
    CEFE.cd_makeVac hq.cd_g hq.cd_Ω (hq.cd_d.of_le le_self_add) hq.sliced
  refine ⟨⟨⟨cd, CEFE.cd_rawconn cd, ?_, CEFE.Raw.skew_conn (CEFE.makeVac b.c q),
    fun _ => rfl, fun _ => rfl⟩, he⟩, eg⟩
  rw [eg]
  exact hq.sliced.self_of_nhds

lemma metric (hp : p ∈ b.K) : (full b Q).f.g =ᶠ[𝓝 p] b.c.g :=
  (h.field hp).mono fun _ hq => hq.2

lemma cone (hQ : Q = true) : (full b Q).Cone := by
  have past := h.past hQ
  have g := h.metric past.vertex
  refine ⟨past.vertex, past.time_pos, ?_, ?_, ?_, ?_⟩
  · rw [full_Ω]
    exact past.Ω_zero
  · rw [full_Ω]
    exact past.crit
  · change ∃ c : ℝ, c < 0 ∧ Coord.hessian _ _ b.v = c • (full b Q).f.g b.v
    rw [full_Ω, Coord.hessian_congr g EventuallyEq.rfl, g.self_of_nhds]
    exact past.hess
  · filter_upwards [past.cone_iff, g] with q hq eg
    rw [Rig.grad, full_Ω, Coord.gradUp, eg]
    exact hq

lemma bound (hp : p ∈ b.K) (hw : (full b Q).w p = 0) :
    let m := full b Q
    let v := m.topGrad p
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ k m.w q) ∧
    (0 < v 0 ∧ bil (m.f.g p) v v ≤ 0) ∧
    (m.f.Ω p = 0 → 0 < p 0 ∧ bil (m.f.g p) (m.f.grad p) v < 0) := by
  cases Q
  · dsimp only
    rw [Model.topGrad, Rig.grad, full_false, full_Ω,
      Coord.gradUp, Coord.gradUp, (h.metric hp).self_of_nhds]
    exact h.boundary rfl p hp hw
  · exact (one_ne_zero (α := ℝ) hw).elim

variable [Quiet.EdgeAPI] [Static.API] [Align.WarpAPI] [Align.EndAPI]

lemma sleeve_gauge (hx : x ≠ 0) :
    ∀ᶠ q in 𝓝 ((sleeve b).rim x),
      (sleeve b).Gauge (full b Q).f k q ∧ (sleeve b).Still (full b Q).f q := by
  have play := (h.large.rim_play h.aligned hx).1
  have g : (full b Q).f.g =ᶠ[𝓝 ((sleeve b).map ((sleeve b).rim x))] b.c.g := by
    rw [h.large.rim_map hx]
    exact h.metric (h.rim.mpr (h.large.rad_edge hx)).1
  have eq : (sleeve b).metric (full b Q).f =ᶠ[𝓝 ((sleeve b).rim x)] Align.schwEnd := by
    filter_upwards [play, play.self_of_nhds.1.cd_map.continuousAt.eventually g] with q hq eg
    rw [Sleeve.metric, Coord.pullback, eg]
    exact hq.2.2.2
  filter_upwards [play, eq, eq.fderiv (𝕜 := ℝ)] with q hq eq deq
  refine ⟨⟨hq.1.of_le h.high, ?_, ?_⟩, ?_⟩
  · rw [Sleeve.scale, full_Ω]
    exact hq.2.2.1
  · intro hz a b'
    rw [eq]
    exact (Align.EndAPI.normalized_schwEnd hz).value a b'
  · intro hz x y hx hy
    rw [Sleeve.radial, deq]
    exact (Align.EndAPI.normalized_schwEnd hz).radial x y hx hy

lemma valid : (full b Q).Valid k where
  low := le_trans (by decide) h.floor
  high := h.high
  compact := h.compact
  exact_ hp := (h.field hp).mono fun _ hq => hq.1
  local_iff hp hv := by
    rw [full_Ω]
    exact h.local_iff hp hv
  scri hp hv := by
    rw [Rig.grad, full_Ω, Coord.gradUp, (h.metric hp).self_of_nhds]
    exact h.scri hp hv
  gap {p} hp hw := by
    cases Q
    · exact h.gap rfl p hp hw
    · rw [full_true]
      exact ⟨1 / 2, by norm_num, .of_forall (fun _ => by norm_num)⟩
  cd_w hp hw := (h.bound hp hw).1
  top hp hw := (h.bound hp hw).2.1
  transverse hp hw := (h.bound hp hw).2.2
  cone := h.cone
  no_top hQ := by
    change Q = true at hQ
    subst Q
    exact fun _ => rfl
  radius := h.large.pos.trans h.large.ten
  bottom := h.bottom
  rim _ := h.rim
  plot_rim hx := h.large.rim_map hx
  sleeve hx := h.sleeve_gauge hx

lemma portrait : Portrait b Q k :=
  ⟨h.valid, h.floor, h.large, h.aligned, h.metric, h.inner, h.annulus, h.large.rim_factor⟩

end Start

/-! ## A vacuum formula used below and for quiet ray bounds -/

variable {f : Rig}

lemma cartan_vac [CEFE.BridgeAPI] (hf : f.Exact k p) (low : k ≠ 0) :
    Vac f.A f.I 0 p :=
  CEFE.vac_of_exact (hf.cd_raw.differentiableAt low) hf.exact_

lemma regA (hf : ∀ᶠ q in 𝓝 p, f.Exact k q) : Regular f.A k p :=
  ⟨hf.self_of_nhds.cd_A, hf.mono fun _ h => h.good_A⟩

lemma toMetric_A (f : Rig) : toMetric f.A = f.g := funext f.metric_A

lemma Hess [CEFE.BridgeAPI] [GeometryAPI] (hf : ∀ᶠ q in 𝓝 p, f.Exact k q) (low : 2 ≤ k) :
    Coord.hessian f.g f.Ω p =
      -(pair (f.I p) (Y (f.A p)) • f.g p + f.Ω p • sch f.A p) := by
  have hn : k ≠ 0 := (lt_of_lt_of_le (by decide) low).ne'
  have hp := hf.self_of_nhds
  have e := hessian_omegaOf ((regA hf).of_le (le_trans (by decide) low))
    (hp.cd_I.of_le low) (hf.mono (fun _ h => h.parallel hn))
    (cartan_vac hp hn).normal.k
  rw [toMetric_A, f.metric_A] at e
  exact e

/-! ## A finite retarded time

Use coordinates `(u,x)`, angular label nonzero, and the tick
coordinate `s = (1 + u - early)⁻¹`.

`Day`: finite retarded time of the model, in the prescribed range.

`Step`: pointwise results, to be used on neighborhoods through
the endpoints of this range.
-/

section
variable (m : Model)

def slot (u : ℝ) (x : V 3) := tx (m.sl.tick u) x
def land (u : ℝ) (x : V 3) := m.line.pos (slot m u x)
def buoy (u : ℝ) (x : V 3) := m.line.lam (slot m u x) / m.sl.tick u

lemma track_tx (u : ℝ) (x : V 3) : m.track (tx u x) = land m u x := by
  rw [Model.track, tx_zero, sp_tx]
  rfl

structure Day (u : ℝ) (x : V 3) : Prop where
  ne : x ≠ 0
  early : m.sl.early ≤ u
  late : m.quiet = false → u ≤ m.late x

structure Step (k : ℕ∞ω) (u : ℝ) (x : V 3) : Prop where
  ne : x ≠ 0
  pos : 0 < m.sl.tick u
  margin : m.Margin k (slot m u x)
  laws : m.line.Laws m.f (slot m u x) 0
  field : ∀ᶠ p in 𝓝 (land m u x), m.f.Exact k p
  floor : 32 ≤ k

end

structure Hook (b : Box) (m : Model) (k : ℕ∞ω) (u : ℝ) (x : V 3) : Prop
    extends Step m k u x where
  Ω : m.f.Ω = b.c.Ω
  metric : m.f.g =ᶠ[𝓝 (land m u x)] b.c.g

structure Synced (b : Box) (m : Model) (k : ℕ∞ω) (u : ℝ) (x : V 3) : Prop
    extends Hook b m k u x where
  lives : b.gen.Lives b.early (b.rim x) u
  cut : b.cut u x = land m u x
  scale : b.scale u x = buoy m u x

open Function
variable {m : Model} {u v : ℝ}

lemma cd_slot (k : ℕ∞ω) (h : 0 < m.sl.tick u) :
    ContDiffAt ℝ k (uncurry (slot m)) (u, x) :=
  ((m.sl.cd_tick (m.sl.tick_pos.mp h)).comp (u, x) contDiffAt_fst).tx contDiffAt_snd

lemma day_iff (hm : m.Coast k) :
    Day m u x ↔ slot m u x ∈ m.Face ∧ 0 < m.sl.tick u := by
  constructor
  · intro h
    exact (hm.strip_zero h.ne).mp (by
      rw [Model.Strip, sub_zero, add_zero]
      exact ⟨h.early, h.late⟩)
  · intro h
    have ne := (Model.face_tx.mp h.1).1
    have hr := (hm.strip_zero ne).mpr h
    rw [Model.Strip, sub_zero, add_zero] at hr
    exact ⟨ne, hr.1, hr.2⟩

namespace Day

lemma seg (h : Day m u x) (hv : v ∈ uIcc m.sl.early u) : Day m v x := by
  rw [uIcc_of_le h.early] at hv
  exact ⟨h.ne, hv.1, fun hw => hv.2.trans (h.late hw)⟩

lemma first (hm : m.Coast k) (hx : x ≠ 0) : Day m m.sl.early x :=
  ⟨hx, le_rfl, fun hw => (hm.early_lt hx hw).le⟩

lemma endDay (hm : m.Coast k) (hx : x ≠ 0) (hw : m.quiet = false) : Day m (m.late x) x :=
  ⟨hx, (hm.early_lt hx hw).le, fun _ => le_rfl⟩

lemma mem (h : Day m u x) (hm : m.Coast k) : land m u x ∈ m.K :=
  hm.mem ((day_iff hm).mp h).1

lemma top (h : Day m u x) (hm : m.Coast k) (hw : m.quiet = false) :
    m.w (land m u x) = 0 ↔ u = m.late x := by
  rw [land, hm.top ((day_iff hm).mp h).1, slot, tx_zero, sp_tx, Model.late]
  constructor
  · rintro ⟨-, e⟩
    rw [← e, m.sl.ret_tick]
  · rintro rfl
    exact ⟨hw, m.sl.tick_ret _⟩

end Day

namespace Step

variable (h : Step m k u x)
include h

lemma time : m.sl.early - 1 < u := m.sl.tick_pos.mp h.pos
lemma low : k ≠ 0 := (lt_of_lt_of_le (by decide) h.floor).ne'
lemma buoy_pos : 0 < buoy m u x := div_pos h.margin.lam h.pos

lemma land_cd : ContDiffAt ℝ k (uncurry (land m)) (u, x) :=
  h.margin.cd_pos.comp (f := uncurry (slot m)) (u, x) (cd_slot k h.pos)

/-! Velocity in retarded time. -/

lemma land_deriv :
    HasDerivAt (fun t => land m t x) ((buoy m u x)⁻¹ • m.f.grad (land m u x)) u := by
  have e : (buoy m u x)⁻¹ * (-m.sl.tick u * m.line.lam (slot m u x)) =
      -(m.sl.tick u ^ 2) := by
    rw [buoy, inv_div]
    field_simp [h.margin.lam.ne']
  rw [land, h.margin.grad, smul_smul]
  change HasDerivAt _ (((buoy m u x)⁻¹ * (-m.sl.tick u * _)) • _) u
  rw [e]
  exact (hasDerivAt_tx_left (h.margin.cd_pos.differentiableAt h.low)).scomp u
    (m.sl.deriv_tick h.time)

lemma buoy_deriv :
    HasDerivAt (fun t => buoy m t x)
      (pair (m.f.I (land m u x)) (Y (m.f.A (land m u x)))) u := by
  have dl := h.margin.cd_lam.differentiableAt h.low
  let c := slot m u x
  let y := Y (m.f.A (m.line.pos c))
  have basis := h.margin.field.good_A.basis
  have vd : pair (m.line.vel c) y = pd 0 m.line.lam c := by
    have vd := (match_zero ..).mp h.laws.dξ
    rw [Lace.A, D_ξ _ dl] at vd
    dsimp only [y, c]
    rw [← vd, pair_add_left, pair_smul_left, pair_smul_left, basis.unit,
      pair_comm (evalOne _ _)]
    simp only [evalOne, pair_sum_right, pair_smul_right, basis.orth_y, mul_zero,
      Finset.sum_const_zero, add_zero, mul_one]
  have bd : pair (m.f.I (land m u x)) y = m.line.lam c - m.sl.tick u * pd 0 m.line.lam c := by
    apply eq_sub_of_add_eq
    rw [← vd, ← pair_smul_left, ← pair_add_left]
    change pair (m.f.I (m.line.pos c) + c 0 • m.line.vel c) y = _
    rw [← h.margin.ξ, Lace.ξ, pair_smul_left, basis.unit, mul_one]
  have ds := m.sl.deriv_tick h.time
  have deriv := ((hasDerivAt_tx_left dl).scomp u ds).div ds h.pos.ne'
  refine deriv.congr_deriv ?_
  change _ = pair _ y
  rw [bd, smul_eq_mul, comp_apply]
  dsimp only [c, slot]
  field_simp [h.pos.ne']
  ring

end Step

/-! ## Identifying the calibration flow -/

def radio (b : Box) (p : V 4) :=
  -((b.c.g p)⁻¹ * Coord.hessian b.c.g b.c.Ω p).trace / 4

namespace Hook
variable (h : Hook b m k u x)
include h

lemma metric_cd : Coord.IsMetricAt k b.c.g (land m u x) := by
  have f := h.field.self_of_nhds
  refine ⟨f.cd_g.congr_of_eventuallyEq h.metric.symm, ?_, ?_⟩
  · filter_upwards [h.metric, h.field] with q eg hq
    exact eg ▸ hq.sliced.isSymm
  · rw [← h.metric.self_of_nhds]
    exact f.sliced.det_ne

lemma radio_cd : ContDiffAt ℝ 1 (radio b) (land m u x) := by
  have g := h.metric_cd
  have low (i) (hi : i ≤ 32) : i ≤ k := hi.trans h.floor
  have o : ContDiffAt ℝ k b.c.Ω (land m u x) := h.Ω ▸ h.field.self_of_nhds.cd_Ω
  have ho (i) : ContDiffAt ℝ 2 (pd i b.c.Ω) (land m u x) := o.pd i (low _ (by decide))
  have ch := g.christ_contDiffAt (s := 1) (low _ (by decide))
  simp only [contDiffAt_pi] at ch
  have hd : ContDiffAt ℝ 1 (Coord.hessian b.c.g b.c.Ω) (land m u x) := by
    refine contDiffAt_matrix.mpr (fun i j => ((ho j).pd i le_rfl).sub ?_)
    exact ContDiffAt.sum fun a _ => (ch a i j).mul ((ho a).of_le (by decide))
  have hm := ((g.contDiffAt.of_le (low 1 (by decide))).matrix_inv g.det_ne).matrix_mul hd
  refine ContDiffAt.div_const (ContDiffAt.neg ?_) _
  exact ContDiffAt.sum fun i _ => contDiffAt_matrix.mp hm i i

lemma grad : m.f.grad =ᶠ[𝓝 (land m u x)] Coord.gradUp b.c.g b.c.Ω := by
  rw [Rig.grad, h.Ω]
  filter_upwards [h.metric] with p he
  rw [Coord.gradUp, Coord.gradUp, he]

lemma domain : (u, land m u x, buoy m u x) ∈ b.gen.domain := by
  have a := (h.field.self_of_nhds.cd_grad (j := 1)
    (le_trans (by decide) h.floor)).congr_of_eventuallyEq h.grad.symm
  set s := (u, land m u x, buoy m u x)
  have r : ContDiffAt ℝ 1 (fun z : ℝ × V 4 × ℝ => z.2.2⁻¹) s :=
    contDiffAt_snd.snd.inv h.buoy_pos.ne'
  exact (r.smul (a.comp s contDiffAt_snd.fst)).prodMk
    (h.radio_cd.comp s contDiffAt_snd.fst)

variable [CEFE.BridgeAPI] [GeometryAPI]

lemma radio_eq :
    radio b (land m u x) = pair (m.f.I (land m u x)) (Y (m.f.A (land m u x))) := by
  have e := Hess h.field (le_trans (by decide) h.floor)
  have ho : m.f.Ω (land m u x) = 0 := h.margin.scri
  rw [ho, zero_smul, add_zero] at e
  rw [radio, ← h.Ω, Coord.hessian_congr h.metric.symm EventuallyEq.rfl,
    e, ← h.metric.self_of_nhds, mul_neg, mul_smul_comm]
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.field.self_of_nhds.sliced.det_ne),
    Matrix.trace_neg, neg_neg, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, mul_div_cancel_right₀ _ (by norm_num)]

end Hook

lemma sync [CEFE.BridgeAPI] [GeometryAPI]
    (init : (land m b.early x, buoy m b.early x) = b.rim x)
    (h : ∀ v ∈ uIcc b.early u, Hook b m k v x) : Synced b m k u x := by
  have g : b.gen.Good := odeC_good _
  have s : b.gen.Sol (fun v => (land m v x, buoy m v x)) (uIcc b.early u) := by
    intro v hv
    have hc := h v hv
    have dv := hc.land_deriv
    have dr := hc.buoy_deriv
    rw [hc.grad.self_of_nhds] at dv
    rw [← hc.radio_eq] at dr
    exact ⟨hc.domain, (dv.prodMk dr).hasDerivWithinAt⟩
  have e := g.eq_of_sol isPreconnected_uIcc s left_mem_uIcc right_mem_uIcc
  rw [init] at e
  exact ⟨h u right_mem_uIcc, ⟨_, s, init⟩, congrArg Prod.fst e, congrArg Prod.snd e⟩

namespace Portrait
variable (h : Portrait b Q k)
include h

lemma init (hx : x ≠ 0) :
    (land (full b Q) b.early x, buoy (full b Q) b.early x) = b.rim x := by
  show (land _ (full b Q).sl.early x, buoy _ (full b Q).sl.early x) = _
  rw [land, buoy, slot, Sleeve.tick_early, Model.pos_one, Model.lam_one, div_one,
    h.model.plot_rim hx]
  exact Prod.ext rfl (h.factor hx)

variable [CoastAPI]

lemma coast : (full b Q).Coast k := CoastAPI.coast h.model

variable [FrameAPI]

lemma hook (hd : Day (full b Q) u x) :
    ∀ᶠ z in 𝓝 (u, x), Hook b (full b Q) k z.1 z.2 := by
  obtain ⟨hf, ht⟩ := (day_iff h.coast).mp hd
  have cs := (cd_slot (x := x) k ht).continuousAt
  have hm := h.coast.margin hf
  have cl : ContinuousAt (uncurry (land (full b Q))) (u, x) :=
    hm.self_of_nhds.cd_pos.continuousAt.comp (f := uncurry _) cs
  have ct : ContinuousAt (fun z : ℝ × V 3 => (full b Q).sl.tick z.1) (u, x) :=
    (continuous_apply 0).continuousAt.comp cs
  have ne : ∀ᶠ z in 𝓝 (u, x), z.2 ≠ 0 := continuousAt_snd.eventually_ne hd.ne
  have mem := hd.mem h.coast
  filter_upwards [ne, ct.eventually (lt_mem_nhds ht),
    cs.eventually hm, cs.eventually (FrameAPI.frame h.model h.floor _ hf),
    cl.eventually (eventually_eventually_nhds.mpr (h.model.exact_ mem)),
    cl.eventually (eventually_eventually_nhds.mpr (h.metric mem))]
    with z hz ht hm laws field g
  exact ⟨⟨hz, ht, hm, laws, field, h.floor⟩, full_Ω b Q, g⟩

variable [CEFE.BridgeAPI] [GeometryAPI]

lemma synced (hd : Day (full b Q) u x) :
    ∀ᶠ z in 𝓝 (u, x), Synced b (full b Q) k z.1 z.2 := by
  have e : ∀ᶠ z in 𝓝 (u, x), ∀ v ∈ uIcc b.early z.1, Hook b (full b Q) k v z.2 := by
    refine Evolution.eventually_uIcc tendsto_const_nhds continuousAt_fst ?_
    intro v hv
    rw [← nhds_prod_eq]
    exact (continuousAt_snd.prodMk continuousAt_fst.snd).eventually (h.hook (hd.seg hv))
  filter_upwards [e] with z hz
  exact sync (h.init (hz _ left_mem_uIcc).ne) hz

lemma one (hd : Day (full b Q) u x) : Synced b (full b Q) k u x :=
  (h.synced hd).self_of_nhds

lemma runs (hd : Day (full b Q) u x) : b.Runs u x := by
  refine ⟨hd.early, (h.one hd).lives, ?_⟩
  intro t ht
  have dt := hd.seg (Icc_subset_uIcc ht)
  rw [(h.one dt).cut]
  exact dt.mem h.coast

end Portrait

lemma Step.outward (h : Step m k u x) {g : V 4 → ℝ}
    (hg : DifferentiableAt ℝ g (land m u x))
    (neg : let p := land m u x
           bil (m.f.g p) (m.f.grad p) (Coord.gradUp m.f.g g p) < 0) :
    ∃ d < 0, HasDerivAt (fun v => g (land m v x)) d u := by
  refine ⟨_, ?_, hg.hasFDerivAt.comp_hasDerivAt u h.land_deriv⟩
  rw [map_smul, ← Tide.grad_bil_rev h.field.self_of_nhds.sliced, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr h.buoy_pos) neg

lemma next_lt {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d u) (hd : d < 0) :
    ∀ᶠ v in 𝓝[>] u, g v < g u := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsGT_le_nhdsNE u)
  filter_upwards [ht.eventually (gt_mem_nhds hd), self_mem_nhdsWithin] with v hv huv
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr huv), zero_mul] at hv
  exact sub_neg.mp hv

namespace Portrait

variable [CoastAPI] [FrameAPI] [CEFE.BridgeAPI] [GeometryAPI]
  (h : Portrait b Q k)
include h

lemma after (hx : x ≠ 0) (hw : Q = false) :
    ∀ᶠ t in 𝓝[>] ((full b Q).late x), b.cut t x ∉ b.K := by
  have hd := Day.endDay h.coast hx hw
  have top := (hd.top h.coast hw).mpr rfl
  have mem := hd.mem h.coast
  have s := h.one hd
  have hg := (h.model.cd_w mem top).self_of_nhds.differentiableAt s.low
  obtain ⟨d, hn, dv⟩ :=
    s.outward hg (h.model.transverse mem top s.margin.scri).2
  have e : ∀ᶠ v in 𝓝 ((full b Q).late x), Synced b (full b Q) k v x :=
    (continuousAt_id.prodMk continuousAt_const).eventually (h.synced hd)
  filter_upwards [next_lt dv hn, e.filter_mono nhdsWithin_le_nhds] with t ht st
  rw [top] at ht
  rw [st.cut]
  exact fun hm => ht.not_ge (h.model.w_nonneg hm)

lemma day (hx : x ≠ 0) (r : b.Runs u x) : Day (full b Q) u x := by
  refine ⟨hx, r.1, fun hw => ?_⟩
  by_contra! hu
  obtain ⟨v, hv, hv'⟩ := ((h.after hx hw).and (show
    ∀ᶠ v in 𝓝[>] ((full b Q).late x), v ∈ Ioo ((full b Q).late x) u
      from Ioo_mem_nhdsGT hu)).exists
  exact hv (r.2.2 v ⟨((h.coast.early_lt hx hw).trans hv'.1).le, hv'.2.le⟩)

lemma runs_iff (hx : x ≠ 0) : b.Runs u x ↔ Day (full b Q) u x :=
  ⟨h.day hx, h.runs⟩

lemma cover (hp : p ∈ b.K) (hz : b.c.Ω p = 0) (hn : fderiv ℝ b.c.Ω p ≠ 0) :
    ∃ u x, x ≠ 0 ∧ b.Runs u x ∧ b.cut u x = p := by
  rw [← full_Ω b Q] at hz hn
  obtain ⟨c, hc, rfl⟩ := h.coast.cover hp hz
  have ht : 0 < c 0 := by
    refine lt_of_le_of_ne ((h.coast.edge_nonneg hc.1).trans hc.2.1) (fun he => hn ?_)
    have hv := (h.coast.tip hc).mpr he.symm
    rw [hv.2]
    exact (h.model.cone hv.1).crit
  set u := (full b Q).sl.ret (c 0)
  have tick : (full b Q).sl.tick u = c 0 := Sleeve.tick_ret _ _
  have eq : slot (full b Q) u (sp c) = c := by rw [slot, tick, tx_sp]
  have day : Day (full b Q) u (sp c) := by
    rw [day_iff h.coast, eq, tick]
    exact ⟨hc, ht⟩
  exact ⟨_, _, day.ne, h.runs day, by rw [(h.one day).cut, land, eq]⟩

lemma regular (hx : x ≠ 0) (r : b.Runs u x) :
    b.c.Ω (b.cut u x) = 0 ∧ fderiv ℝ b.c.Ω (b.cut u x) ≠ 0 ∧ 0 < b.scale u x := by
  have hd := h.day hx r
  have s := h.one hd
  obtain ⟨hf, ht⟩ := (day_iff h.coast).mp hd
  have mem := hd.mem h.coast
  have nv : ¬ (full b Q).Tip (land _ u x) := fun hv => ht.ne' ((h.coast.tip hf).mp hv)
  have hp := (h.model.scri mem nv s.margin.scri).1
  rw [s.cut, s.scale, ← s.Ω]
  refine ⟨s.margin.scri, fun he => ?_, s.buoy_pos⟩
  unfold Rig.grad Coord.gradUp pd at hp
  rw [he] at hp
  change 0 < (_ *ᵥ (0 : V 4)) 0 at hp
  rw [Matrix.mulVec_zero] at hp
  exact lt_irrefl _ hp

lemma unique {y : V 3} (hx : x ≠ 0) (r : b.Runs u x) (hy : y ≠ 0) (t : b.Runs v y)
    (e : b.cut u x = b.cut v y) : u = v ∧ dir x = dir y := by
  have hd := h.day hx r
  have hd' := h.day hy t
  obtain ⟨hf, ht⟩ := (day_iff h.coast).mp hd
  rw [(h.one hd).cut, (h.one hd').cut] at e
  have un := h.coast.unique hf ((day_iff h.coast).mp hd').1 ht e
  simp only [slot, tx_zero, sp_tx] at un
  refine ⟨?_, un.2⟩
  rw [← (full b Q).sl.ret_tick u, un.1, Sleeve.ret_tick]

lemma cut_cd (hx : x ≠ 0) (r : b.Runs u x) :
    ContDiffAt ℝ k (uncurry b.cut) (u, x) :=
  have hs := h.synced (h.day hx r)
  hs.self_of_nhds.land_cd.congr_of_eventuallyEq (hs.mono fun _ s => s.cut)

end Portrait

/-! ## Finite windows -/

namespace Portrait
variable [CoastAPI] [FrameAPI] [CEFE.BridgeAPI] [GeometryAPI]
  (h : Portrait b false k)
include h

lemma top_iff {x : V 3} (hx : x ≠ 0) (r : b.Runs u x) :
    b.w (b.cut u x) = 0 ↔ u = (full b false).late x := by
  have d := h.day hx r
  rw [(h.one d).cut]
  exact d.top h.coast rfl

lemma final_eq (hx : x ≠ 0) : b.final x = (full b false).late x := by
  have r := h.runs (Day.endDay h.coast hx rfl)
  obtain ⟨rf, ef⟩ : b.Runs (b.final x) x ∧ b.w (b.cut (b.final x) x) = 0 :=
    Classical.epsilon_spec (p := fun u => b.Runs u x ∧ b.w (b.cut u x) = 0)
      ⟨_, r, (h.top_iff hx r).mpr rfl⟩
  exact (h.top_iff hx rf).mp ef

lemma final_cd (hx : x ≠ 0) : ContDiffAt ℝ k b.final x :=
  (h.coast.late_cd hx rfl).congr_of_eventuallyEq
    ((eventually_ne_nhds hx).mono fun _ hy => h.final_eq hy)

lemma early_lt_final (hx : x ≠ 0) : b.early < b.final x := by
  rw [h.final_eq hx]
  exact h.coast.early_lt hx rfl

lemma runs_window (hx : x ≠ 0) :
    b.Runs u x ↔ u ∈ Icc b.early (b.final x) := by
  rw [h.runs_iff hx, h.final_eq hx]
  exact ⟨fun d => ⟨d.early, d.late rfl⟩, fun hu => ⟨hx, hu.1, fun _ => hu.2⟩⟩

end Portrait

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF
