module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Long.Long
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Console.Quench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation

/-!
# Projection of the camera: from late estimates to the interior service

We give quantitative hypotheses solely on the absolute prototype and
equation (`Shine`, `Action`). These can be tested on the CPU timescale.
Here we show how they supply the tests for the interior stability theorem
and set the launch parameters.

Also gives high precision at seams for the gauge constraint (`Shield`
hypothesis). This is independent from projection; it is for actual
launching. The further properties needed *across* launches and for
merging are not addressed here.

* `Shine.project`: parameters to use the Interior service.
* `Shine.quiet`: on the prototype, the absolute-time equation's gauge
  is negligible throughout the needed interior.
* `Shine.sharp_ev`: hence at seams, gauge constraint and reduced equation
  for the **physical** prototype are negligible, to all required orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow
open Set Filter Ultra CPU EAlg EAlg.Reduced Camera Console
open Param (YY)
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

variable [Clock]

/-- The estimates through radius .1325. All clocks here are absolute,
not referred to the launching time. -/
def Room (x : Hy (V 4)) : Prop := Ev (rad (sp x) ≤ 0.1325)

structure Shine [Target] (c : Hy Camera) (s : Hy Stockroom) (β : Hy ℝ) : Prop where
  console : Std YY c.toConsole
  cabinet : Ev c.Cabinet
  stock : Std YY s
  ok : Ev s.Ok
  exponent : Std YY β
  range : Ev (β ∈ Ioc 0 1)
  smooth : Ev (ContDiff ℝ ∞ c.U)
  low (x : Hy (V 4)) : Late (x 0) → Room x →
    Ev (c.U x ∈ s.val ∧ jnorm (Merger.reserve Target.r) c.U x ≤ s.B)
  read (i : Hy ℤ) : Late (i * c.T) → Ev (|c.reading c.δ c.U i| ≤ hc (i * c.T) ^ β)
  tight [Scale] (x : Hy (V 4)) : Alive (x 0) → Room x →
    ∀ k : Hy ℕ, Std YY k → Ev (1 ≤ k) →
      jnorm (k + 2) c.U x ≺[Budget.level YY] (hh ^ k)⁻¹
  residual [Scale] (x : Hy (V 4)) : Alive (x 0) → Room x →
    ∀ k : Hy ℕ, Std YY k → jnorm k (c.accel c.U) x ≺[powb] 1
  high : ∃ C : Hy (ℕ → ℝ), ∀ x : Hy (V 4), Late (x 0) → Room x →
    Ev (∀ k, jnorm k c.U x ≤ C k * (hc (x 0) ^ (2 * k))⁻¹)

/-- Factory settings (order and cutoff irrelevant). -/
def reset : Keys := ⟨0, 0, 0⟩

/-- Geometry control parameters. -/
structure Weather where
  bounds : High.Bounds
  duration : ℝ
  speed : ℝ
  proximity : ℝ

def Weather.Valid (w : Weather) : Prop :=
  w.bounds.Good ∧ 0 < w.duration ∧ 0 < w.speed ∧ 0 < w.proximity

def Weather.frame (w : Weather) (K : Set Cassette) (C : ℝ) : Short.Frame Cassette :=
  ⟨K, C, w.bounds, w.duration, w.speed, w.proximity⟩

structure ClearSky (c : Hy Camera) (w : Hy Weather) : Prop where
  std : Std YY w
  valid : Ev w.Valid
  geometry (η : Hy ℝ) : Std YY η → Ev (η ∈ Ioc 0 1) →
    ∃ Q : Hy ℝ, Std YY Q ∧ Ev (0 < Q) ∧ ∀ a b : Hy ℕ,
      Ev (Param.Y ≤ yr (b * c.T)) →
      Ev (a ∈ Icc (Long.back b (hc (b * c.T))) b) →
      Ev (Short.Geometry (c.rig reset) (w.frame ∅ 0) a b (hc (b * c.T)) η Q)

structure Action (c : Hy Camera) : Prop where
  drive : ∃ u : Hy (V 4 → V 10), Long.Close u c.U ∧ Long.Drivable u c.accel
  sky : ∃ w : Hy Weather, ClearSky c w

/-- Parameters for issuing services at a gauge of precision represented
by H. It may differ slightly from the wavelength of the clock (for
example a simpler comparison wavelength constant within each year). -/
def Project [Target] (c : Hy Camera) (j q : Hy ℕ) : Prop :=
  Ev (0 < q ∧
    ∀ H : ℕ → ℝ, (∀ᶠ i in atTop, hc (i * c.T) ∈ Icc (H i ^ 2) (H i)) →
    ∀ [BaseStation] [BiSeries] [BiGauge],
    BaseStation.P = c.T → BiSeries.proto = decode ∘ c.U → BiGauge.i = c.static →
      let _ : Scene := ⟨H, j, q⟩
      ∃ _svc : Service, API)

end

/-! ## Late-cycle transfer -/

lemma cycle_ev [Clock] [ClockOK] (ends : Long.Ends)
    {T : Hy ℝ} (p : Ev (0 < T)) {P : Hy (ℕ → Prop)}
    (h : ∀ i : Hy ℕ, Late (i * T) → Ev (P i)) :
    Ev (∀ᶠ i in atTop, P i) := by
  obtain ⟨t, ht⟩ := ends.late
  have lt : Late t := Param.late_Y.mono ht
  have unif : Ev (∀ i : ℕ, t ≤ i * T → P i) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => h i (lt.mono hi)
  exact filter_all _ => by
    have td : Tendsto (fun i : ℕ => i * T) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const ¡p
    exact (td.eventually (eventually_ge_atTop t)).mono ¡unif

lemma hc_cycle [Clock] [ClockOK] (ends : Long.Ends)
    {T : Hy ℝ} (p : Ev (0 < T)) :
    Ev (Tendsto (fun i : ℕ => hc (i * T)) atTop (𝓝[>] 0)) :=
  filter_all _ => tendsto_nhdsWithin_iff.mpr
    ⟨(¡ends.tends).comp (tendsto_natCast_atTop_atTop.atTop_mul_const ¡p),
      .of_forall fun _ => (¡ClockOK.hc_positive) _⟩

namespace Shine

variable [Clock] [ClockOK] [Target] {c : Hy Camera} {s : Hy Stockroom} {β : Hy ℝ}
variable (h : Shine c s β)
include h

omit [ClockOK] in
lemma pos : Ev (0 < c.T) := filter_all _ => (¡h.cabinet).per.pos

omit [ClockOK] in
lemma period : Std YY c.T := h.console.map (·.T)

/-- Every order with a fixed expense schedule at any live center,
uniformly usable throughout a polynomial window. -/
lemma expensive :
    ∃ D : Hy (ℕ → ℝ), ∀ [Scale] (t : Hy ℝ), Alive t →
      ∀ x : Hy (V 4), x 0 - t ≲[powb] 1 → Room x →
        Ev (∀ k, jnorm k c.U x ≤ D k * (hc t ^ (2 * k))⁻¹) := by
  obtain ⟨C, hcst⟩ := h.high
  refine ⟨fun k => |C k| * 2 ^ (2 * k), ?_⟩
  intro _ t alive x dx room
  have lower : Ev (hc t / 2 ≤ hc (x 0)) := by
    have sm : Ev (-1 / 2 ≤ hc (x 0) / hc t - 1) := by ugrow [alive.shift_hc dx]
    exact filter_all _ => by
      have ge : 1 / 2 ≤ hc (x 0) / hc t := by rarith [¡sm]
      rarith [(le_div_iff₀ ¡(hc_pos t)).mp ge]
  exact filter_all _ => by
    intro k
    refine ((¡(hcst x (alive.shift dx).late room)) k).trans ?_
    dsimp only
    rw [mul_assoc, ← div_eq_mul_inv (2 ^ (2 * k)), ← inv_div, ← div_pow]
    have pt : 0 < hc t / 2 := half_pos ¡(hc_pos t)
    exact mul_le_mul (le_abs_self _) (inv_anti₀ (pow_pos pt _)
      (pow_le_pow_left₀ pt.le ¡lower _))
      (inv_nonneg.mpr (pow_nonneg (¡(hc_pos (x 0))).le _)) (abs_nonneg _)

variable {i : Hy ℕ} {x : Hy (V 4)}

omit [ClockOK] in
private lemma distance [Scale] (i : Hy ℕ) (hx : Ev (x ∈ c.region)) :
    (x + c.zv i) 0 - i * c.T ≲[powb] 1 := by
  have lo : Ev (-2 * c.o < x 0) := filter_all _ => (¡hx).1.1
  have hi : Ev (x 0 < c.T + 2 * c.o) := filter_all _ => (¡hx).1.2
  change x 0 + i * c.T - i * c.T ≲[powb] 1
  simp only [add_sub_cancel_right]
  ugrow [lo, hi, h.period.level_bound, (h.console.map (·.o)).level_bound, level_le_powb]

private lemma absolute [Scale] (alive : Alive (i * c.T)) (hx : Ev (x ∈ c.region)) :
    Alive ((x + c.zv i) 0) ∧ Room (x + c.zv i) := by
  refine ⟨alive.shift (h.distance i hx), ?_⟩
  exact filter_all _ => by
    change rad (sp x + 0) ≤ _
    rw [add_zero]
    exact (¡hx).2.trans (by norm_num)

omit [ClockOK] in
lemma reading (late : Late (i * c.T)) :
    Ev (|c.b i 0| ≤ hc (i * c.T) ^ β) := by
  have l : Late (((i : ℤ) : ℝ) * c.T) := by simpa only [Int.cast_natCast] using late
  exact filter_all _ => by
    have e := (¡(h.read _ l))
    simpa only [b, vabs_zero, Int.cast_natCast] using! e

lemma lowChart (late : Late (i * c.T)) :
    Ev (c.Exposed s i ∧ c.Window i (Merger.reserve Target.r) s.B) := by
  let : Scale := ⟨hc (i * c.T)⟩
  have alive : Alive (i * c.T) := late.alive
  have el : Ev (∀ x ∈ c.region,
      c.U (x + c.zv i) ∈ s.val ∧
      jnorm (Merger.reserve Target.r) c.U (x + c.zv i) ≤ s.B) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      h.low _ (h.absolute alive hx).1.late (h.absolute alive hx).2
  have tiny := alive.ok.strict_rpow h.exponent (filter_all _ => (¡h.range).1)
  have small : Ev (hh ^ β ≤ 1 / 2 ∧ hh ^ β ≤ c.T / 4) :=
    .and (by ugrow [tiny])
      (by ugrow [tiny, (h.period.map Inv.inv).level_bound, level_le_sub, h.pos])
  exact filter_all _ => by
    refine ⟨⟨fun _ _ => (¡h.smooth).contDiffAt, fun x hx => ((¡el) x hx).1,
      fun x hx => (jnorm_mono ?_).trans ((¡el) x hx).2,
      (¡(h.reading late)).trans (le_min (¡small).1 (¡small).2)⟩, fun x hx => ((¡el) x hx).2⟩
    unfold Merger.reserve
    omega

private lemma high_chart (ends : Long.Ends) :
    Ev (∀ k, ∃ m : ℕ, ∀ᶠ i in atTop, c.Window i k (hc (i * c.T) ^ m)⁻¹) := by
  obtain ⟨D, cost⟩ := h.expensive
  have all : Ev (∀ᶠ i : ℕ in atTop, ∀ x ∈ c.region, ∀ k,
      jnorm k c.U (x + c.zv i) ≤ D k * (hc (i * c.T) ^ (2 * k))⁻¹) :=
    cycle_ev ends h.pos fun i late =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => by
        let : Scale := ⟨hc (i * c.T)⟩
        have alive : Alive (i * c.T) := late.alive
        exact cost _ alive _ (h.distance i hx) (h.absolute alive hx).2
  exact filter_all _ => by
    intro k
    have lim : Tendsto (fun i : ℕ => (hc (i * c.T))⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp ¡(hc_cycle ends h.pos)
    refine ⟨2 * k + 1, ?_⟩
    filter_upwards [¡all, lim.eventually (eventually_ge_atTop (D k))] with i hi p x hx
    rw [pow_succ, mul_inv_rev]
    exact (hi x hx k).trans (mul_le_mul_of_nonneg_right p
      (inv_pos.mpr (pow_pos ((¡ClockOK.hc_positive) _) _)).le)

/-! ## Launch assumptions for the concrete plant -/

lemma mainChart (late : Late (i * c.T)) {j : Hy ℕ} (sj : Std YY j) (pj : Ev (1 ≤ j)) :
    Ev (c.Window i (j + 2) (hc (i * c.T) ^ j)⁻¹) := by
  let : Scale := ⟨hc (i * c.T)⟩
  have alive : Alive (i * c.T) := late.alive
  have pos : Ev (0 < (hh ^ j)⁻¹) := filter_all _ => inv_pos.mpr (pow_pos ¡alive.ok.pos _)
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨ax, rx⟩ := h.absolute alive hx
  change Ev (_ ≤ (hh ^ j)⁻¹)
  ugrow [pos, h.tight _ ax rx j sj pj]

private lemma residualChart (late : Late (i * c.T)) {j n : Hy ℕ}
    (sj : Std YY j) (sn : Std YY n) :
    Ev (∀ x ∈ c.region, jnorm j (c.accel c.U) (x + c.zv i) ≤ hc (i * c.T) ^ n) := by
  let : Scale := ⟨hc (i * c.T)⟩
  have alive : Alive (i * c.T) := late.alive
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨ax, rx⟩ := h.absolute alive hx
  have e := ax.ok.powb_strict_iff.mp (h.residual _ ax rx j sj) _ (sn.map Nat.cast)
  simp only [Real.rpow_natCast] at e
  exact filter_all _ => (le_abs_self _).trans (¡e).le

variable {b : Hy Book}
variable (bk : Ev (b.toStockroom = s ∧ b.Ok c.toConsole))
include bk

private lemma exposed (late : Late (i * c.T)) :
    Ev (c.Exposed b.toStockroom i ∧ c.Window i (Merger.reserve Target.r) b.B) :=
  filter_all _ => by rw [(¡bk).1]; exact (¡(h.lowChart late))

private lemma develop (ends : Long.Ends) {χ : Hy (V 3 → ℝ)} {j a : Hy ℕ}
    (cut : Ev (Short.Cutoff χ))
    (sj : Std YY j) (order : Ev (Merger.reserve Target.r + 20 ≤ j))
    (sa : Std YY a) (power : Ev ((j + 1) * j ≤ a)) :
    Ev (c.Print b (fun i => hc (i * c.T)) χ j j a β) := by
  have pj : Ev (1 ≤ j) := filter_all _ => le_trans (by omega) ¡order
  have ex : Ev (∀ᶠ i in atTop, c.Exposed b.toStockroom i ∧
      c.Window i (Merger.reserve Target.r) b.B) := cycle_ev ends h.pos (fun _ => h.exposed bk)
  have read : Ev (∀ᶠ i in atTop, |c.b i 0| ≤ hc (i * c.T) ^ β) :=
    cycle_ev ends h.pos (fun _ => h.reading)
  have main : Ev (∀ᶠ i in atTop, c.Window i (j + 2) (hc (i * c.T) ^ j)⁻¹) :=
    cycle_ev ends h.pos (fun _ l => h.mainChart l sj pj)
  have residual : Ev (∀ᶠ i : ℕ in atTop, ∀ x ∈ c.region,
      jnorm j (c.accel c.U) (x + c.zv i) ≤ hc (i * c.T) ^ (a * 20 + 1)) :=
    cycle_ev ends h.pos (fun _ l => h.residualChart l sj (sa.map (· * 20 + 1)))
  exact filter_all _ =>
    ⟨(¡bk).2, ⟨(¡cut).1, (¡cut).2.1⟩, (¡cut).2.2, ¡(hc_cycle ends h.pos), ¡order, ¡power, ¡h.range,
      (¡ex).mono fun _ hi => hi.1, (¡ex).mono fun _ hi => hi.2,
      ¡read, ¡main, ¡(h.high_chart ends), ¡residual⟩

end Shine

/-! ## Stability tests: book and geometry -/

def Book.minor (b : Book) : ℝ :=
  max 1 (max (b.pulseCost 24) (b.site 24 * max (b.wire 24) b.B))

def Weather.mix (w : Weather) (b : Book) : Short.Frame Cassette :=
  w.frame b.compact b.minor

namespace Book.Ok
variable {d : Console} {b : Book}

private lemma valid (h : b.Ok d) {w : Weather} (hw : w.Valid) :
    Short.Valid d.hardware (w.mix b) where
  compact := h.compact_set
  dom := h.compact_good
  low := le_max_left ..
  margin := h.pos
  period := h.period
  bounds := hw.1
  duration := hw.2.1
  speed := hw.2.2.1
  proximity := hw.2.2.2

variable {c : Camera} (h : b.Ok c.toConsole) {i : ℕ} (e : c.Exposed b.toStockroom i)
include h e

private lemma push : Short.PushRegular (c.rig reset) i where
  regular {_} hu := (param_reg h.toCabinet reset e.warm 0).push hu
  add {_ _} hu hv _ hx := h.push_add e reset hu hv hx
  smul {_} hu t _ hx := h.push_smul e reset hu t hx
  tail {_} _ _ hx := push_tail h.toCabinet reset _ hx

private lemma pushBound {k : ℕ} {C : ℝ} (hk : b.pulseCost k ≤ C) :
    Short.PushBound (c.rig reset) i k C :=
  fun _ hv _ _ _ hd hs _ hx ht =>
    (h.push_cost e reset _ hv hd hs hx ht).trans (mul_le_mul_of_nonneg_right hk hd)

private lemma agrees : Long.Agrees (c.rig reset) i c.U c.accel b.r := by
  intro v w hw he x hx
  exact Camera.agrees h.toCabinet reset hw.reg e.warm v (fun y hy => (he y hy).2) hx

private lemma coefficient [Target] (w : Weather) (r : ℝ) (M : ℕ)
    (l : c.Window i (Merger.reserve Target.r) b.B)
    (high : ∀ k ∈ Icc 1 M, ∀ x : V 4, x 0 ∈ c.I →
      jnorm k ((c.rig reset).base i) x ≤ (r ^ k)⁻¹)
    (cheap : b.pulseCost M ≤ r⁻¹) :
    Short.Coeff (c.rig reset) (w.mix b) i r M where
  regular := (param_reg h.toCabinet reset e.warm 0).param (l := 0)
    ⟨reg_zero _, fun _ _ => jnorm_zero_fun.le, abs_zero.le⟩
  low := {
    compact := fun _ hx => h.base_compact e reset hx
    low := by
      intro x hx
      refine le_max_of_le_right (le_max_of_le_right ((h.base_cost e reset 24 hx).trans
        (mul_le_mul_of_nonneg_left (max_le_max le_rfl ?_) (h.site_pos _).le)))
      exact (jnorm_mono (by unfold Merger.reserve; omega)).trans (l _ (shutter_region hx)) }
  high := high
  push := h.push e
  cost := h.pushBound e (le_max_of_le_right (le_max_left ..))
  cost_more := h.pushBound e cheap

end Book.Ok

namespace Shine

variable [Clock] [ClockOK] [Target] {c : Hy Camera} {s : Hy Stockroom} {β : Hy ℝ}
variable (h : Shine c s β)
variable {b : Hy Book} (sb : Std YY b) (bk : Ev (b.toStockroom = s ∧ b.Ok c.toConsole))
include h

private lemma site [Scale] {i : Hy ℕ} (alive : Alive (i * c.T))
    {x : Hy (V 4)} (hx : Ev (x 0 ∈ c.I)) :
    Alive (c.site i x 0) ∧ Room (c.site i x) :=
  h.absolute alive (filter_all _ => shutter_region ¡hx)

include sb bk

private lemma highBase [Scale] {i : Hy ℕ} (alive : Alive (i * c.T))
    {k : Hy ℕ} (sk : Std YY k) (kp : Ev (1 ≤ k))
    {x : Hy (V 4)} (hx : Ev (x 0 ∈ c.I)) :
    Ev (jnorm k ((c.rig reset).base i) x ≤ (hh ^ k)⁻¹) := by
  obtain ⟨ax, rx⟩ := h.site alive hx
  have tight := h.tight _ ax rx k sk kp
  have lt : Ev (0 < hh ^ k ∧ hh ^ k ≤ hh) :=
    filter_all _ => ⟨pow_pos ¡ax.ok.pos _,
      pow_le_of_le_one (¡ax.ok.pos).le (¡ax.ok.lt_one).le (Nat.ne_zero_of_lt ¡kp)⟩
  have huge : hh ≺[Budget.level YY] 1 :=
    fun e => ax.ok.strict (e.mono level_le_sub)
  have z : Ev (b.site k * b.wire k ≤ (hh ^ k)⁻¹) := by
    ugrow [huge, lt.left, lt.right, (sb.map₂ sk (fun b k => b.site k * b.wire k)).level_bound]
  have q : Ev (b.site k * jnorm (k + 2) c.U (c.site i x) ≤ (hh ^ k)⁻¹) := by
    ugrow [tight, lt.left, (sb.map₂ sk Book.site).level_bound]
  exact filter_all _ => by
    refine ((¡bk).2.base_cost (¡(h.exposed bk alive.late)).1 reset _ ¡hx).trans ?_
    rw [mul_max_of_nonneg _ _ ((¡bk).2.site_pos _).le]
    exact max_le ¡z ¡q

private lemma short [Scale] (w : Hy Weather) {i : Hy ℕ} (alive : Alive (i * c.T))
    (M : Hy ℕ) (sM : Std YY M) :
    Ev (Short.Coeff (c.rig reset) (w.mix b) i hh M) := by
  have high : Ev (∀ k ∈ Icc 1 M, ∀ x : V 4, x 0 ∈ c.I →
      jnorm k ((c.rig reset).base i) x ≤ (hh ^ k)⁻¹) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hk => ev_forall.mpr fun _ =>
      ev_imp.mpr (h.highBase sb bk alive
        (sM.of_le (filter_all _ => (¡hk).2)) (filter_all _ => (¡hk).1))
  have cheap : Ev (b.pulseCost M ≤ hh⁻¹) :=
    (alive.ok.huge _ (sb.map₂ sM Book.pulseCost)).mono le_of_lt
  have ex := h.exposed bk alive.late
  exact filter_all _ => (¡bk).2.coefficient (¡ex).1 _ _ _ (¡ex).2 ¡high ¡cheap

private lemma defect [Scale] {i : Hy ℕ} (alive : Alive (i * c.T))
    (k : Hy ℕ) (sk : Std YY k) (x : Hy (V 4)) (hx : Ev (x 0 ∈ c.I)) :
    jnorm k ((c.rig reset).defect i) x ≺[powb] 1 := by
  obtain ⟨ax, rx⟩ := h.site alive hx
  have nn : Ev (0 ≤ jnorm k ((c.rig reset).defect i) x) := .of_forall (jnorm_nonneg ..)
  have bound : Ev (jnorm k ((c.rig reset).defect i) x ≤
      b.site k * jnorm k (c.accel c.U) (c.site i x)) :=
    filter_all _ => (¡bk).2.defect_cost (¡(h.exposed bk alive.late)).1 reset _ ¡hx
  ugrow [nn, bound, h.residual _ ax rx _ sk, (sb.map₂ sk Book.site).level_bound, level_le_powb]

lemma tests {w : Hy Weather} (sky : ClearSky c w) :
    Long.Tests (c.rig reset) (w.mix b) c.U c.accel where
  hardware := h.console.map Console.hardware
  frame := sky.std.map₂ sb Weather.mix
  valid := filter_all _ => (¡bk).2.valid ¡sky.valid
  coeff _ alive := h.short sb bk w alive
  seam _ _ := filter_all _ => fun _ hx => matches_base ¡h.cabinet reset _ hx
  residual _ alive := h.defect sb bk alive
  sensor i late k sk := by
    refine ⟨_, _, sb.map Book.r, sb.map₂ sk Book.readingCost, ?_⟩
    exact filter_all _ => by
      have ok := (¡bk).2
      have ex := (¡(h.exposed bk late)).1
      exact ⟨ok.rpos, ok.reading_pos _, param_reg ¡h.cabinet reset ex.warm _,
        ok.estimates ex reset _, ok.agrees ex⟩
  geometry := sky.geometry

end Shine

/-! ## Adjusting the precision schedule -/

@[instance_reducible]
def repack (s : Scene) (H : ℕ → ℝ) : Scene := ⟨H, s.j0, 2 * s.q⟩

lemma API.repack [Target] [BaseStation] [BiGauge] [BiSeries] [s : Scene] [Service]
    (api : API) (pos : ∀ᶠ i in atTop, 0 < s.h i)
    {H : ℕ → ℝ} (step : ∀ᶠ i in atTop, s.h i ∈ Icc (H i ^ 2) (H i)) :
    @API _ _ _ _ (repack s H) _ := by
  have ready : ∀ᶠ n in atTop, ∀ r : Request, @Ready _ _ (Interior.repack s H) n r → Ready n r := by
    filter_upwards [step] with n hn r hr
    have p : H n ^ (2 * s.q) ≤ s.h n ^ s.q := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) hn.1 _
    obtain ⟨a, b, c, d, e, f, g⟩ := hr
    exact ⟨a, b, c, d, fun _ hx => (e _ hx).trans p, fun _ hx => (f _ hx).trans p, g.trans p⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp (step.and pos)
  have q (m) (hm : k ≤ m) := Real.rpow_le_rpow (hk m hm).2.le (hk m hm).1.2 api.alpha_pos.le
  refine @API.mk _ _ _ _ (Interior.repack s H) _ api.margin_pos api.margin_lt api.alpha_pos
    ?_ api.drift ?_ ?_ ?_ ?_
  · filter_upwards [api.exact, ready] with n ok rd r hr
    exact ok r (rd r hr)
  · intro j
    obtain ⟨N, d⟩ := api.drift_small j
    exact ⟨max k N, fun n m h r t ht =>
      (d n m ((le_max_right ..).trans h) r t ht).trans (q _ ((le_max_left ..).trans h))⟩
  · obtain ⟨N, d⟩ := api.close
    refine ⟨max k N, ?_⟩
    intro n m h r x hx
    have j := d n m ((le_max_right ..).trans h) r x hx
    exact ⟨j.1, j.2.trans (q _ ((le_max_left ..).trans h))⟩
  · intro n r j
    obtain ⟨D, d⟩ := api.high n r j
    refine ⟨2 * D, ?_⟩
    filter_upwards [d, eventually_ge_atTop k] with m h hm x hx
    obtain ⟨p, w⟩ := hk (n + m) (by omega)
    rw [pow_mul]
    exact (h x hx).trans (inv_anti₀ (pow_pos (sq_pos_of_pos (w.trans_le p.2)) _)
      (pow_le_pow_left₀ (sq_nonneg _) p.1 _))
  · filter_upwards [api.continuity, ready] with n ok rd
    intro ι l r r₀ hr hs
    exact ok l r r₀ (rd _ hr) (hs.mono fun _ => rd _)

/-! ## Projection -/

/-- Choose parameters in the ultrapower and extract the classical service.
Includes the option of changing wavelength to a comparable issuance schedule. -/
theorem Shine.project [Clock] [ClockOK] [Target] [ReducedAPI] [PlantAPI] [Long.API]
    {c : Hy Camera} {s : Hy Stockroom} {β : Hy ℝ}
    (h : Shine c s β) (ends : Long.Ends) (action : Action c) :
    ∃ j q : Hy ℕ, Std YY j ∧ Std YY q ∧ Project c j q := by
  obtain ⟨u, close, drive⟩ := action.drive
  obtain ⟨w, sky⟩ := action.sky
  obtain ⟨b, sb, bk⟩ := (h.stock.map₂ h.console
      (fun s d b => b.toStockroom = s ∧ Book.Ok b d)).ev_exists.mp
    (filter_all _ => (¡h.cabinet).issue ¡h.ok)
  obtain ⟨χ, j, _, sj, large, start⟩ := Long.API.stable ends
    c.hardware c.program (w.mix b) u c.U c.accel close drive (h.tests sb bk sky)
    _ (.const (Merger.reserve Target.r + 20))
  obtain ⟨a, sa, power, stable⟩ := start _ (sj.map fun j => (j + 1) * j)
  have develop := h.develop bk ends large.left sj large.right sa power
  refine ⟨_, _, sj, sj.map₂ sa (fun j a => 2 * (a * (j + 30))), ?_⟩
  exact filter_all _ => by
    have pr := (¡develop)
    constructor
    · dsimp only
      have := pr.positive
      positivity
    intro H step _ _ _ base proto gauge
    let := ticket (fun i => hc (i * c.T)) j a
    obtain ⟨svc, api⟩ := pr.service ¡stable base proto gauge
    exact ⟨svc, api.repack (.of_forall fun _ => (¡ClockOK.hc_positive) _) step⟩

/-! ## Gauge sharpness

Given an a priori estimate `Rewind` with standard constants and
the needed comparison to a stationary field, we can run the estimate
over duration L². We obtain the gauge function itself negligible
throughout radius .1324.

To test seam outputs C,F at high orders, we evaluate them assuming
equilibrium slots (valid in a seam collar) by a fixed stationary function,
with controlled jet cost and Lipschitz constant, using the reduced acceleration
as part of the argument to simplify computing F. Then interpolate from
values, ending through radius .1323 for the splicing construction.
-/

open PDE WJ

def Shield [Clock] (c : Hy Camera) : Prop :=
  ∃ (n k : Hy ℕ) (v : Hy (V 4 → V 10)) (r A : Hy ℝ), Std YY k ∧ Std YY r ∧ Std YY A ∧
    Ev (0 < r ∧ c.Rewind n k v r A) ∧
    ∀ x : Hy (V 4), Late (x 0) → Room x → Ev (Hit n x (c.U - v) r)

namespace Shine

variable [Clock] [ClockOK] [Target] {c : Hy Camera} {s : Hy Stockroom} {β : Hy ℝ}
variable (h : Shine c s β)
include h

private lemma readQuiet [Scale] {t : Hy ℝ} (at' : Alive t)
    {r : Hy ℝ} (sr : Std YY r) (rp : Ev (0 < r)) :
    Ev (|c.reading c.δ c.U (SmoothBranching.cycle c.T t)| ≤ r) := by
  let i : Hy ℤ := SmoothBranching.cycle c.T t
  have mono : i * c.T - t ≲[powb] 1 := by
    have e : Ev (0 ≤ t - i * c.T ∧ t - i * c.T < c.T) :=
      filter_all _ => phase_mem ¡h.pos _
    have flip : Ev (i * c.T - t = -(t - i * c.T)) := .of_forall (neg_sub ..).symm
    ugrow [flip, e.left, e.right, h.period.level_bound, level_le_powb]
  have l := (at'.shift mono).late
  have small : Ev (hc (i * c.T) ^ β ≤ r) := by
    ugrow [(at'.shift mono).same_rpow h.exponent,
      at'.ok.strict_rpow h.exponent (filter_all _ => (¡h.range).1), rp,
      (sr.map Inv.inv).level_bound, level_le_sub]
  exact filter_all _ => (¡(h.read i l)).trans ¡small

lemma quiet (shield : Shield c) [Scale]
    {x : Hy (V 4)} (ax : Alive (x 0)) (rx : Ev (rad (sp x) ≤ 0.1324)) :
    ‖c.siren x‖ ≺[powb] 1 := by
  obtain ⟨n, k, v, r, A, sk, sr, sA, wind, close⟩ := shield
  let m : Hy ℤ := SmoothBranching.cycle c.T (x 0 - L ^ 2)
  have front : Ev (L ^ 2 ≤ x 0 - m * c.T ∧ x 0 - m * c.T < L ^ 2 + c.T) :=
    filter_all _ => by
      obtain ⟨l, u⟩ := phase_mem ¡h.pos (x 0 - L ^ 2)
      unfold phase at l u
      dsimp only [m]
      exact ⟨by rarith [l], by rarith [u]⟩
  have start : Ev (m * c.T < x 0) :=
    filter_all _ => sub_pos.mp ((sq_pos_of_pos ¡ax.ok.L_pos).trans_le (¡front).1)
  have alive (t : Hy ℝ)
      (ht : Ev (m * c.T - c.T - 2 ≤ t ∧ t ≤ x 0 + c.T + 2)) : Alive t := by
    apply ax.shift
    have span : Ev (|t - x 0| ≤ L ^ 2 + 2 * c.T + 2) :=
      filter_all _ => abs_le.mpr
        ⟨by rarith [(¡ht).1, (¡front).2],
         by rarith [(¡ht).2, ¡h.pos, sq_nonneg L]⟩
    ugrow [span, h.period.level_bound, ax.ok.L_sub, level_le_powb, sub_le_powb]
  have box : Ev (∀ y ∈ Box (m * c.T - c.T - 2) (x 0 + c.T + 2) 0.1325, Hit n y (c.U - v) r) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy =>
      close y (alive _ (filter_all _ => (¡hy).1)).late (filter_all _ => (¡hy).2)
  have ear : Ev (∀ t ∈ Icc (m * c.T - 1) (x 0 + 1),
      |c.reading c.δ c.U (SmoothBranching.cycle c.T t)| ≤ r) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht =>
      h.readQuiet (alive t (filter_all _ =>
        ⟨by rarith [(¡ht).1, ¡h.pos], by rarith [(¡ht).2, ¡h.pos]⟩))
        sr wind.left
  refine ax.ok.negl_iff.mpr fun a sa => ?_
  have err : Ev (c.Error k c.δ c.U (Box (m * c.T) (x 0) 0.1324) (hh ^ a)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have ay := alive (y 0) (filter_all _ =>
      ⟨by rarith [(¡hy).1.1, ¡h.pos], by rarith [(¡hy).1.2, ¡h.pos]⟩)
    have room : Room y := filter_all _ => (¡hy).2.trans (by norm_num)
    have e := ay.ok.powb_strict_iff.mp (h.residual _ ay room k sk) _ sa
    exact filter_all _ => (le_abs_self _).trans (¡e).le
  have g : Ev (‖c.siren x‖ ≤ A * (Real.exp (m * c.T - x 0) + hh ^ a)) :=
    filter_all _ => (¡wind).2 m ¡start ¡rx ⟨¡box, ¡ear⟩ (¡(ax.ok.rpow_pos a)).le ¡err
  have d : Ev (0 < Real.exp (m * c.T - x 0) ∧ Real.exp (m * c.T - x 0) ≤ hh ^ a) :=
    filter_all _ => by
      refine ⟨Real.exp_pos _, ?_⟩
      rw [Real.rpow_def_of_pos ¡ax.ok.pos, Real.exp_le_exp]
      have eq : L = -Real.log hh := Real.log_inv _
      have ge := mul_le_mul_of_nonneg_right (show a ≤ L from (¡(ax.ok.hugeL _ sa)).le)
        (¡ax.ok.L_pos).le
      have l := (¡front).1
      rw [eq] at l ge
      rarith [l, ge]
  have nn : Ev (0 ≤ ‖c.siren x‖) := .of_forall (norm_nonneg _)
  ugrow [nn, g, d.left, d.right, sA.level_bound, level_le_sub]

end Shine

namespace Seam

abbrev Parcel := V 4 × Jet1 (V 10) × V 10
abbrev Tests := Mat 4 4 × V 4 × Mat 4 4

def wrap (c : Camera) (i : ℕ) (x : V 4) : Parcel :=
  (x, j1 c.U (x + c.zv i), c.accel c.U (x + c.zv i))

def test (d : Console) (p : Parcel) : Tests :=
  (Real.exp (sunset 0 p.1) • decode p.2.1.1,
    C (d.env 0 0 p.1, p.2.1),
    negative p.2.1.1 p.2.2)

lemma test_cd {d : Console} (h : d.Cabinet) {p : Parcel} (g : Good p.2.1.1) :
    ContDiffAt ℝ ∞ (test d) p := by
  unfold test
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
  · exact (((sunset_cd (c := 0) contDiff_const).contDiffAt.comp p contDiffAt_fst).exp.smul
      (decode_cd contDiffAt_snd.fst.fst))
  · exact C_cd (((h.smooth 0 0).contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd.fst) g
  · exact (negative_cd (z := (p.2.1.1, p.2.2)) g).comp p (f := fun z : Parcel => (z.2.1.1, z.2.2))
      (contDiffAt_snd.fst.fst.prodMk contDiffAt_snd.snd)

def crate (s : Stockroom) : Set Parcel :=
  Metric.closedBall 0 1 ×ˢ
    (Metric.closedBall 0 s.B ∩ (Prod.fst ⁻¹' s.val)) ×ˢ Metric.closedBall 0 1

structure Fee (d : Console) (s : Stockroom) (k : ℕ) (I B : ℝ) (L₀ : NNReal) : Prop where
  same (x : V 4) : ‖x‖ ≤ 1 → jnorm k id x ≤ I
  lip : LipschitzOnWith L₀ (test d) (crate s)
  rate {x v M} : Hit k x v M → v x ∈ crate s → 1 ≤ M →
    Hit k x ((test d) ∘ v) (B * M ^ k)

lemma fee {d : Console} {s : Stockroom} (h : d.Cabinet) (hs : s.Ok) (k : ℕ) :
    ∃ I B L₀, Fee d s k I B L₀ := by
  have compact : IsCompact (crate s) :=
    (isCompact_closedBall ..).prod (((isCompact_closedBall ..).inter_right
      (hs.compact.isClosed.preimage continuous_fst)).prod (isCompact_closedBall ..))
  have cd (p) (hp : p ∈ crate s) := test_cd h (p := p) (hs.good _ hp.2.1.2)
  obtain ⟨I, _, same⟩ := jet_bound (k := k) (isCompact_closedBall (0 : V 4) 1)
    (fun _ _ => contDiffAt_id)
  have hc (p) (hp : p ∈ crate s) : ContDiffAt ℝ k (test d) p :=
    (cd _ hp).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B, _, comp⟩ := jet_comp (E := V 4) compact hc
  have loc : LocallyLipschitzOn (crate s) (test d) := by
    intro p hp
    obtain ⟨L, t, ht, lip⟩ := ((cd p hp).of_le (by decide)).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, lip⟩
  obtain ⟨L, hl⟩ := loc.exists_lipschitzOnWith_of_compact compact
  exact ⟨I, B, L, fun x hx => same x (mem_closedBall_zero_iff.mpr hx), hl,
    fun hit mem ge => ⟨(hc _ mem).comp _ hit.1, comp hit.1 mem ge hit.2⟩⟩

def output (c : Camera) (i : ℕ) (x : V 4) : Tests :=
  let g := c.printout i
  (g x, Ein.C c.static g x, Ein.F c.static g x)

variable {c : Camera} {i : ℕ} {x : V 4}
variable [ReducedAPI]

private lemma scan (h : c.Cabinet) (sm : ContDiff ℝ ∞ c.U)
    (hx : |x 0| < c.o) (g : Good (c.U (x + c.zv i))) :
    output c i =ᶠ[𝓝 x] (test c.toConsole) ∘ wrap c i ∧
    (output c i x).2.1 = c.siren (x + c.zv i) := by
  have hu (y : V 4) : ContDiffAt ℝ 2 c.U y := sm.contDiffAt.of_le (by decide)
  refine ⟨?_, (printout_eq h i hx.le (hu _) g).1⟩
  have op : IsOpen {y | Good (c.U (y + c.zv i))} :=
    isOpen_good.preimage (sm.continuous.comp (continuous_id.add continuous_const))
  filter_upwards [op.mem_nhds g,
    (continuous_apply (0 : Fin 4)).abs.continuousAt.eventually (gt_mem_nhds hx)] with y gy hy
  obtain ⟨a, b⟩ := printout_eq h i (x := y) hy.le (hu _) gy
  simp only [output, a, b, siren, alarm_eq, Function.comp_apply, test, wrap]
  rw [h.static_slots _ _ i hy.le, ← h.static_slots 0 0 0 hy.le]
  have z : c.zv 0 = 0 := by
    simp [zv]
    funext j
    cases j using Fin.cases <;> rfl
  rw [z, add_zero]
  rfl

omit [ReducedAPI] in
private lemma shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k r f} {y : V 4} (hf : Hit k (x + y) (E := E) f r) :
    Hit k x (fun z => f (z + y)) r :=
  ⟨hf.1.fun_comp x (contDiffAt_id.add contDiffAt_const),
    (jnorm_comp_add_right ..).trans_le hf.2⟩

lemma Fee.scan (h : c.Cabinet) {s : Stockroom} (hs : s.Ok)
    {k : ℕ} {I B M : ℝ} {L₀ : NNReal} (fee : Fee c.toConsole s k I B L₀)
    (sm : ContDiff ℝ ∞ c.U) (hx : |x 0| < c.o) (tiny : ‖x‖ ≤ 1)
    (low : c.U (x + c.zv i) ∈ s.val) (bound : jnorm 1 c.U (x + c.zv i) ≤ s.B)
    (high : jnorm (k + 1) c.U (x + c.zv i) ≤ M)
    (small : jnorm k (c.accel c.U) (x + c.zv i) ≤ 1)
    (m : 1 ≤ M) (big : I ≤ M) :
    Hit k x (output c i) (B * M ^ k) ∧
    ‖(output c i x).2‖ ≤ max ‖c.siren (x + c.zv i)‖
      (L₀ * jnorm k (c.accel c.U) (x + c.zv i)) := by
  have g := hs.good _ low
  obtain ⟨e, alarm⟩ := Seam.scan h sm hx g
  let y := x + c.zv i
  have id_cost : Hit k x id M := ⟨contDiffAt_id, (fee.same _ tiny).trans big⟩
  have u : Hit (k + 1) y c.U M :=
    ⟨sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), high⟩
  have err : Hit k y (c.accel c.U) 1 := by
    have cd : ContDiffAt ℝ ∞ (c.accel c.U) y := by
      rw [funext (c.accel_eq c.U)]
      exact form_resid_cd ((h.smooth ..).contDiffAt.prodMk
        (j2_cd sm.contDiffAt (by decide))) g
    exact ⟨cd.of_le (WithTop.coe_le_coe.mpr le_top), small⟩
  have w : Hit k x (wrap c i) M := id_cost.pair ((shift u.jet).pair (shift (err.mono m)))
  have mem : wrap c i x ∈ crate s :=
    ⟨mem_closedBall_zero_iff.mpr tiny, ⟨mem_closedBall_zero_iff.mpr
      ((norm_j1 (sm.contDiffAt.of_le (by decide))).trans bound), low⟩,
      mem_closedBall_zero_iff.mpr err.value⟩
  constructor
  · have a := fee.rate w mem m
    exact ⟨a.1.congr_of_eventuallyEq e, (jnorm_congr e).trans_le a.2⟩
  rw [Prod.norm_def, alarm]
  refine max_le_max le_rfl ?_
  rw [e.self_of_nhds, Function.comp_apply]
  let q : Parcel := (x, j1 c.U y, 0)
  have qm : q ∈ crate s := ⟨mem.1, mem.2.1, mem_closedBall_zero_iff.mpr (by simp [q])⟩
  have z : (test c.toConsole q).2.2 = 0 := negative_zero _
  have lip := fee.lip.norm_sub_le mem qm
  rw [← sub_zero (test _ _).2.2, ← z]
  rw [Prod.norm_def, Prod.norm_def] at lip
  refine (((le_max_right ..).trans (le_max_right ..)).trans lip).trans
    (mul_le_mul_of_nonneg_left ?_ L₀.2)
  have e' : wrap c i x - q = (0, 0, c.accel c.U y) := by simp [wrap, q, y]
  rw [e', Prod.norm_def, Prod.norm_def]
  simpa using! norm_le_jnorm k (c.accel c.U) y

end Seam
namespace Shine

open Seam

variable [Clock] [ClockOK] [Target] {c : Hy Camera} {s : Hy Stockroom} {β : Hy ℝ}
    [ReducedAPI] [Scale] {i : Hy ℕ}
variable (h : Shine c s β) (shield : Shield c)
include h shield

def exposure (k : ℕ) := (k + 1) * k + 1

private lemma spot (alive : Alive (i * c.T)) (x : Hy (V 4))
    (hx : Ev (|x 0| < c.o ∧ rad (sp x) ≤ 0.1324 ∧ ‖x‖ ≤ 1))
    (k : Hy ℕ) (sk : Std YY k) :
    Ev (Hit k x (output c i) (hh ^ exposure k)⁻¹) ∧
      ‖(output c i x).2‖ ≺[powb] 1 := by
  let y : Hy (V 4) := x + c.zv i
  have ay : Alive (y 0) := alive.shift <| .of_abs_le (filter_all _ => by
    change |x 0 + i * c.T - i * c.T| ≤ |1|
    rw [add_sub_cancel_right, abs_one]
    exact (norm_le_pi_norm _ _).trans (¡hx).2.2)
  have disk : Ev (rad (sp y) ≤ 0.1324) :=
    filter_all _ => by change rad (sp x + 0) ≤ _; rw [add_zero]; exact (¡hx).2.1
  have room : Room y := filter_all _ => (¡disk).trans (by norm_num)
  obtain ⟨rate, sr, price⟩ := ((h.console.map₂ h.stock Prod.mk).map₂ sk
    (fun p k (r : ℝ × ℝ × NNReal) => Fee p.1 p.2 k r.1 r.2.1 r.2.2)).ev_exists.mp
    (filter_all _ => by obtain ⟨a, b, l, h⟩ := fee ¡h.cabinet ¡h.ok k; exact ⟨(a, b, l), h⟩)
  let M : Hy ℝ := (hh ^ (k + 1))⁻¹
  have m₀ : Ev (hh⁻¹ ≤ M) :=
    filter_all _ => inv_anti₀ (pow_pos ¡ay.ok.pos _)
      (pow_le_of_le_one (¡ay.ok.pos).le (¡ay.ok.lt_one).le (by omega))
  have small := h.residual _ ay room k sk
  have g : Ev (jnorm (k + 1 + 2) c.U y ≤ M) := by
    have p : Ev (0 < (hh ^ (k + 1))⁻¹) := filter_all _ => inv_pos.mpr (pow_pos ¡ay.ok.pos _)
    change Ev (_ ≤ (hh ^ (k + 1))⁻¹)
    ugrow [p, h.tight _ ay room _ (sk.map (· + 1)) (.of_forall (Nat.succ_pos _))]
  have sm : Ev (jnorm k (c.accel c.U) y ≤ 1) := by ugrow [small]
  have low := h.low _ ay.late room
  have same := ay.ok.huge _ (sr.map Prod.fst)
  have cost := ay.ok.huge _ (sr.map (·.2.1))
  have nn : Ev (0 ≤ ‖(output c i x).2‖) := .of_forall (norm_nonneg _)
  have estimate : Ev (Hit k x (output c i) (hh ^ exposure k)⁻¹ ∧
      ‖(output c i x).2‖ ≤ ‖c.siren y‖ + rate.2.2 * jnorm k (c.accel c.U) y) :=
    filter_all _ => by
      have one : 1 ≤ M := (¡ay.ok.huge.one_lt).le.trans ¡m₀
      obtain ⟨f, t⟩ := (¡price).scan (x := x) (i := i) ¡h.cabinet ¡h.ok ¡h.smooth
        (¡hx).1 (¡hx).2.2 (¡low).1
        ((jnorm_mono (by unfold Merger.reserve; omega)).trans (¡low).2)
        ((jnorm_mono (by omega)).trans ¡g) ¡sm one ((¡same).le.trans ¡m₀)
      refine ⟨f.mono ?_, t.trans (max_le
        (le_add_of_nonneg_right (mul_nonneg rate.2.2.2 (jnorm_nonneg ..)))
        (le_add_of_nonneg_left (norm_nonneg _)))⟩
      rw [exposure, pow_succ, pow_mul, mul_inv_rev, ← inv_pow]
      exact mul_le_mul_of_nonneg_right (¡cost).le (pow_nonneg (zero_le_one.trans one) _)
  refine ⟨estimate.left, ?_⟩
  ugrow [nn, estimate.right, h.quiet shield ay disk, small,
    (sr.map (fun t => (t.2.2 : ℝ))).level_bound, level_le_powb]

private def testable (c : Camera) (y : V 4) : Prop :=
  |y 0| < c.o ∧ rad (sp y) ≤ 0.1324 ∧ ‖y‖ ≤ 1

omit h shield [Clock] [ClockOK] [Target] [ReducedAPI] [Scale] in
private lemma ball {d : Camera} (x : V 3) (hx : rad x ≤ 0.1323)
    {y} (hy : y ∈ Metric.ball (tx 0 x) (min d.o 0.00001)) : testable d y := by
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hy
  have t : |y 0| ≤ ‖y - tx 0 x‖ := by simpa using norm_le_pi_norm (y - tx 0 x) 0
  have u : ‖sp y - x‖ ≤ 0.00001 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_
    exact (norm_le_pi_norm (y - tx 0 x) j.succ).trans hy.2.le
  have v : rad (sp y - x) ≤ 2 * 0.00001 :=
    (rad_le _).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr (by norm_num)) u (norm_nonneg _) (by norm_num))
  have r : rad (sp y) ≤ 0.1324 := by
    calc
      _ ≤ _ := sub_le_iff_le_add.mp (rad_sub_rad_le (sp y) x)
      _ ≤ _ := (add_le_add v hx).trans (by norm_num)
  refine ⟨t.trans_lt hy.1, r, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_⟩
  cases j using Fin.cases
  · exact t.trans (hy.2.le.trans (by norm_num))
  · exact (norm_le_pi_norm (sp y) _).trans ((norm_le_rad _).trans (r.trans (by norm_num)))

lemma sharp (alive : Alive (i * c.T)) {x : Hy (V 3)} (hx : Ev (rad x ≤ 0.1323))
    (k : Hy ℕ) (sk : Std YY k) :
    Ev (Hit k (tx 0 x) (output c i) (hh ^ exposure k)⁻¹) ∧
      jnorm k (fun z => (output c i z).2) (tx 0 x) ≺[powb] 1 := by
  let ρ : Hy ℝ := min c.o 0.00001
  have sr : Std YY ρ := h.console.map (fun d => min d.o 0.00001)
  have rp : Ev (0 < ρ) := filter_all _ => lt_min (¡h.cabinet).pos (by norm_num)
  have hm : Ev (tx 0 x ∈ Metric.ball (tx 0 x) ρ) :=
    filter_all _ => Metric.mem_ball_self ¡rp
  have ok (y : Hy (V 4)) (hy : Ev (y ∈ Metric.ball (tx 0 x) ρ)) : Ev (testable c y) :=
    filter_all _ => ball _ ¡hx ¡hy
  refine ⟨(h.spot shield alive _ (ok _ hm) k sk).1, ?_⟩
  have sk' := sk.map (· + 1)
  have poly := alive.ok.powb_rpow (sk'.map fun j => (exposure j : ℝ))
  simp only [Real.rpow_natCast] at poly
  have sep : 1 ≲[powb] ρ := by ugrow [rp, (sr.map Inv.inv).level_bound, level_le_powb]
  have small : jnorm k (fun z => (output c i z).2) (tx 0 x) ≺₀[powb] 1 := by
    refine ((InterpCone.of_ball hm).scale sep).jnorm_little (powb_powers sk')
      (fun y hy => (h.spot shield alive _ (ok _ hy) _ sk).2.little)
      ?_ (.of_forall (Nat.lt_succ_self _))
    intro y hy
    have a := (h.spot shield alive _ (ok _ hy) _ sk').1
    exact (JetAt.of_bound (by ugrow [poly]) a).snd
  ugrow [small]

omit [Scale] in
lemma sharp_ev (ends : Long.Ends)
    (k Q : Hy ℕ) (sk : Std YY k) (sQ : Std YY Q) :
    Ev (∀ᶠ i : ℕ in atTop, ∀ x : V 3, rad x ≤ 0.1323 →
      Hit k (tx 0 x) (c.printout i) (hc (i * c.T) ^ exposure k)⁻¹ ∧
      Hit k (tx 0 x) (Ein.C c.static (c.printout i)) (hc (i * c.T) ^ Q) ∧
      Hit k (tx 0 x) (Ein.F c.static (c.printout i)) (hc (i * c.T) ^ Q)) := by
  refine cycle_ev ends h.pos fun i late => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  let : Scale := ⟨hc (i * c.T)⟩
  have alive : Alive (i * c.T) := late.alive
  obtain ⟨b, t⟩ := h.sharp shield alive hx k sk
  have e := alive.ok.powb_strict_iff.mp t _ (sQ.map Nat.cast)
  simp only [Real.rpow_natCast] at e
  exact filter_all _ => by
    obtain ⟨cd, hi⟩ := (¡b)
    have hi' := (jnorm_prodMk cd.fst cd.snd).symm.trans_le hi
    have lo := (jnorm_prodMk cd.snd.fst cd.snd.snd).symm.trans_le ((le_abs_self _).trans (¡e).le)
    exact ⟨⟨cd.fst, (max_le_iff.mp hi').1⟩,
      ⟨cd.snd.fst, (max_le_iff.mp lo).1⟩, ⟨cd.snd.snd, (max_le_iff.mp lo).2⟩⟩

end Shine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior
