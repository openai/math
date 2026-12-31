module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize.RSiloPrize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire

/-!
# Extra accuracy for the annulus: transfer of tests

In the compact iteration, the checkpoint for soft data will carry
special accuracy in the annulus. As elsewhere this has to be
adjudicated on real data, and useful when we only have a reading of
them in the zoom.

* Accuracy of the metric itself, against a special model, in a range
  of low depths.
* Accuracy of effective equations, as strong as the end of the
  allocation of earnings for the year. This part is *off* the apertures,
  and holds even for all optical directions (without a cone test).

Pairing (`Exchange`) the real and zoomed data, meeting the requirements
(`Extra`) lets us clear a real test (`SureR`). That test in turn supplies
a version (`Sure`) for use at ingress. The latter transfer will use
periodicity to accommodate unbounded time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

/-!
## Extra checks: metric gap and exterior accuracy

In a small annulus kept on the sleeve, we keep two accuracy budgets.

* Against the token macroscopic metric (for compatibility of junction
  operations), across the whole ring.
* Density and optics, at a high rate, outside certain apertures.
  This is useful because of where an inlet region of high accuracy for
  the next year lies.

Here is the basic test and transfer at one point, when we have effective
fields coupled to the checkpoint data.
-/

section

open Ultra
open scoped Matrix.Norms.Elementwise

/-- Accuracy test at a point. -/
def ClearR (cost : ℝ) (x : Fin 4 → ℝ) (r : Prize ℝ ℂ) (goal : Plate.Fn ℝ) : Prop :=
  ‖r.E x‖ ≤ cost ∧
  ∀ ξ, ξ ⬝ᵥ ξ = 1 → ‖goal (x, ξ) - r.graph (x, ξ)‖ ≤ cost

variable [Zoom]

/-- Accuracy in the zoom. -/
def Clear (cost : ℝ) (x : Fin 4 → K) (r : Prize K KC) (p : Plate K) : Prop :=
  (∀ i j, Price cost (r.E x i j)) ∧
  ∀ ξ, ξ ⬝ᵥ ξ = 1 → Price cost (p.target (x, ξ) - r.graph (x, ξ))

theorem Clear.mono {cost cost' : ℝ} {x r p} (h : Clear cost x r p) (hc : cost' ≤ cost) :
    Clear cost' x r p :=
  ⟨fun i j => (h.1 i j).mono hc, fun ξ e => (h.2 ξ e).mono hc⟩

/-- Needed transfer facts on unit vectors. -/
structure Compass : Prop where
  paid (ξ : Fin 3 → K) : ξ ⬝ᵥ ξ = 1 → ExactPrice 0 ξ
  lift (ξ : Fin 3 → K) : ξ ⬝ᵥ ξ = 1 →
    ∃ ξr : Hy (Fin 3 → ℝ), Reads ξ ξr ∧ Ev (ξr ⬝ᵥ ξr = 1)
  image (ξr : Hy (Fin 3 → ℝ)) : Ev (ξr ⬝ᵥ ξr = 1) →
    ∃ ξ : Fin 3 → K, ξ ⬝ᵥ ξ = 1 ∧ Reads ξ ξr

theorem price_norm {A R : Type} [AddCommGroup A] [_root_.Module K A]
    [Prices A] [Arcs A] [Cart A] [Reps A R]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
    {a : A} {x : Hy R} (h : Reads a x)
    {c : ℝ} (b : Ev (‖x‖ ≤ stepR c)) : Price c a := by
  apply h.price_norm_raw_iff.mpr
  intro q hq
  filter_upwards [b, stepR_lt hq] with _ hx hc using hx.trans_lt hc

variable {x : Fin 4 → K} {X : Hy (Fin 4 → ℝ)}
  {r : Prize K KC} {R : Hy (Prize ℝ ℂ)} {p : Plate K} {G : Hy (Plate.Fn ℝ)}

theorem of_clearR (k : Compass) (rR : r.Link R) (pG : ModelsOn p.target G Plate.band)
    (hx : Reads x X) {c : ℝ} (h : Ev (ClearR (stepR c) X R G)) :
    Clear c x r p := by
  constructor
  · exact price_matrix_iff.mp
      (price_norm (rR.density (Set.mem_univ _) hx) (h.mono fun h => h.1))
  · intro ξ hu
    obtain ⟨ξr, v, e⟩ := k.lift ξ hu
    have w : (x, ξ) ∈ Plate.band := k.paid ξ hu
    have s := hx.pair v
    apply price_norm ((pG w s).sub (rR.graph w s))
    filter_upwards [h, e] with _ h e using h.2 _ e

theorem Clear.down {c' : ℝ} (h : Clear c' x r p)
    (k : Compass) (rR : r.Link R) (pG : ModelsOn p.target G Plate.band)
    (hx : Reads x X) {c : ℝ} (hc : c < c') :
    Ev (ClearR (stepR c) X R G) := by
  unfold ClearR
  apply ev_and.mpr
  constructor
  · have d := rR.density (Set.mem_univ _) hx
    exact (d.norm_lt_stepR ((price_matrix_iff.mpr h.1).high hc)).mono (fun h => h.le)
  · refine ev_forall.mpr fun ξr => ev_imp.mpr fun e => ?_
    obtain ⟨ξ, hu, v⟩ := k.image ξr e
    have w : (x, ξ) ∈ Plate.band := k.paid ξ hu
    have s := hx.pair v
    have d := (pG w s).sub (rR.graph w s)
    exact (d.norm_lt_stepR ((h.2 ξ hu).high hc)).mono (fun h => h.le)

end

/-!
## Clock for transfer of the extra accuracy check

Here we go only as far as testing in a specific time extent (enough in
view of periodicity). On the raw side the extent restriction ensures
all the point coordinates are moderate. We allow a single depth window
for both accuracy items.

The aperture detection test has to be specified separately; its transfer
is one of the clock premises.
-/

section

open T.Glide Ultra

variable [Request] [Design] [Forecast]

/-- Budget for comparison against token metric (at reference weight one). -/
def gaugeUnit (m : Menu) : ℝ := (m.ratio : ℝ) * m.v 233.505

/-- Budget for accuracy, away from apertures. -/
def outerUnit (m : Menu) : ℝ :=
  5.5 * (⟨m, 1, zero_lt_one⟩ : Year).P 31

def gauge (a : Almanac ℝ) : ℝ := a.X ^ (-(gaugeUnit a.page))

def outer (a : Almanac ℝ) : ℝ := a.X ^ (-(outerUnit a.page))

/-- Depth and extent for testing. -/
def SpotR (b : Ann ℝ) (a : Almanac ℝ) (x : Fin 4 → ℝ) : Prop :=
  0.15e-6 * Hall.collar a.X ≤ b.level x ∧ b.level x ≤ 240 * a.dial.a ∧
  ∀ i, |x i| < 10 + 8 / a.time.inherited

variable [Zoom]

/-- Central depth range (for consuming accuracy). -/
def In (b : Ann K) (s : Slip) (x : Fin 4 → K) : Prop :=
  0.155e-6 * Hall.collar s.X ≤ b.level x ∧ b.level x ≤ 200 * s.dial.a

/-- Entire depth range (for preparing to pay for accuracy). -/
def Out (b : Ann K) (s : Slip) (x : Fin 4 → K) : Prop :=
  0.14e-6 * Hall.collar s.X ≤ b.level x ∧ b.level x ≤ 300 * s.dial.a

def Small (s : Slip) (x : Fin 4 → K) : Prop :=
  ∀ i, |x i| < 10 + 8 / s.time.inherited

structure Clock (b : Ann K) (s : Slip)
    (r : Hy (Ann ℝ)) (a : Hy (Almanac ℝ)) : Prop where
  chart : b.Link r
  date : s.Link a
  step : Ev (a.X = stepR (-s.x))
  dial : Reads s.dial a.dial
  freq : 0 < s.time.inherited

/-- Stem for the aperture test (true if away from apertures). -/
structure Screen (b : Ann K) (s : Slip) (away : Hy ((Fin 4 → ℝ) → Prop)) : Prop where
  goes {x} {X : Hy (Fin 4 → ℝ)} (hx : In b s x) (hX : Reads x X) :
    ¬ s.dial.Admit b 200 x → Ev (away X)
  shows {x} {X : Hy (Fin 4 → ℝ)} (hx : Out b s x) (hX : Reads x X) :
    Ev (away X) → ¬ s.dial.Admit b 220 x

variable {b : Ann K} {s : Slip} {r : Hy (Ann ℝ)} {a : Hy (Almanac ℝ)}
  {x : Fin 4 → K} {X : Hy (Fin 4 → ℝ)}

namespace Clock

variable (k : Clock b s r a)
include k

theorem X_eq : s.X = mon (-s.x) :=
  (k.date.X.congr k.step).uniq (.mon _)

theorem X_pos : 0 < s.X := k.X_eq ▸ mon_pos _

theorem collar_pos : 0 < Hall.collar s.X :=
  pow_pos (inv_pos.mpr (pow_pos k.X_pos _)) _

omit k in
theorem lip_pos (s : Slip) : 0 < s.dial.a := mon_pos _

theorem out (h : In b s x) : Out b s x :=
  ⟨(mul_le_mul_of_nonneg_right (by norm_num) k.collar_pos.le).trans h.1,
   h.2.trans (mul_le_mul_of_nonneg_right (by norm_num) (lip_pos s).le)⟩

theorem reads_lo :
    Reads (0.15e-6 * Hall.collar s.X) (0.15e-6 * Hall.collar a.X) := by
  have d : Reads (0.15e-6 : K) (fun [_] => (0.15e-6 : ℝ)) := by
    rw [← show K.real 0.15e-6 = 0.15e-6 by norm_num [map_ofNat]]
    exact Reads.real _
  exact d.mul (((k.date.X.pow _).inv (pow_ne_zero _ k.X_pos.ne')).pow _)

theorem reads_hi : Reads (240 * s.dial.a) (240 * a.dial.a) :=
  (Reads.ofNat 240).mul k.dial.a

theorem reads_clip :
    Reads (10 + 8 / s.time.inherited) (10 + 8 / a.time.inherited) :=
  (Reads.ofNat 10).add ((Reads.ofNat 8).div k.date.time.inherited k.freq.ne')

theorem reads_level (h : Reads x X) : Reads (b.level x) (r.level X) :=
  k.chart.a.mul ((k.chart.pitch (Set.mem_univ _) h).sub k.chart.pdag)

theorem spot (hx : In b s x) (hs : Small s x) (h : Reads x X) :
    Ev (SpotR r a X) := by
  unfold SpotR
  have m := k.reads_level h
  refine ev_and.mpr ⟨?_, ev_and.mpr ⟨?_, ?_⟩⟩
  · exact (k.reads_lo.ev_lt m
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) k.collar_pos) hx.1)).mono (·.le)
  · exact (m.ev_lt k.reads_hi
      (hx.2.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (lip_pos s)))).mono (·.le)
  · apply Filter.eventually_all.mpr
    exact fun i => (h.apply i).abs.ev_lt k.reads_clip (hs i)

theorem of_spot (h : Ev (SpotR r a X)) :
    ∃ x, Reads x X ∧ Out b s x := by
  obtain ⟨q, hq⟩ := moderate_iff.mp k.reads_clip.moderate
  have each (i) : ∃ y : K, Reads y (X i) := by
    refine Moderate.exists_value (moderate_iff.mpr ⟨q, ?_⟩)
    filter_upwards [h, hq] with _ h e using (h.2.2 i).le.trans ((le_abs_self _).trans e)
  choose x hx using each
  have rX : Reads x X := reads_pi_iff.mpr hx
  have m := k.reads_level rX
  refine ⟨x, rX, ?_, ?_⟩
  · exact (le_of_lt (mul_lt_mul_of_pos_right (by norm_num) k.collar_pos)).trans
      (k.reads_lo.le m (h.mono fun h => h.1))
  · exact (m.le k.reads_hi (h.mono fun h => h.2.1)).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (lip_pos s).le)

private theorem raw_pow (u : Menu → ℝ) :
    Ev (a.X ^ (-u a.page) = stepR (s.x * u s.page)) := by
  filter_upwards [k.step, k.date.page] with _ h e
  rw [h, e, stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_mul_neg]

theorem gauge_eq :
    Ev (gauge a = stepR (s.f * s.page.v 233.505)) := by
  rw [Slip.f, mul_assoc]
  exact k.raw_pow gaugeUnit

theorem outer_eq : Ev (outer a = stepR (5.5 * s.year.P 31)) := by
  have h : s.x * outerUnit s.page = 5.5 * s.year.P 31 := by
    rw [outerUnit, mul_left_comm]
    simp only [Year.P, Year.p, Year.f, one_mul, ← mul_assoc]
  rw [← h]
  exact k.raw_pow outerUnit

end Clock

end

/-!
## Extra accuracy at the checkpoint: transfers

An internal test and its transfer to and from the zoom. The coupling
to the active metric need not be exact. In the up direction we first
derive the two budgets, but just for a bounded extent; they can then be
extended by periodicity.
-/

section

open T.Glide Ultra
open scoped Matrix.Norms.Elementwise

variable [Request] [Design] [Forecast]

/-- Raw accuracy. The second metric is the one attached to the token.
`away` tests for being outside some specific apertures. -/
def SureR (b : Ann ℝ) (a : Almanac ℝ) (g ga : Cloth ℝ)
    (p : Prize ℝ ℂ) (goal : Plate.Fn ℝ) (away : (Fin 4 → ℝ) → Prop) : Prop :=
  ∀ x, SpotR b a x →
    ‖g x - ga x‖ ≤ gauge a ∧
    (away x → ClearR (outer a) x p goal)

variable [Zoom]

/-- Derived accuracy to consume. -/
def SureAt (b : Ann K) (s : Slip) (g ga : Cloth K)
    (p : Prize K KC) (q : Plate K) (x : Fin 4 → K) : Prop :=
  Price (s.f * s.page.v 233.5) (g x - ga x) ∧
    (¬ s.dial.Admit b 200 x → Clear (5 * s.year.P 31) x p q)

/-- Incoming. -/
def Sure (b : Ann K) (s : Slip) (g ga : Cloth K) (p : Prize K KC) (q : Plate K) : Prop :=
  ∀ x, In b s x → SureAt b s g ga p q x

/-- Outgoing or prepared (before transfer back to raw). -/
def Extra (b : Ann K) (s : Slip) (g ga : Cloth K) (p : Prize K KC) (q : Plate K) : Prop :=
  ∀ x, Out b s x →
    Price (s.f * s.page.v 233.51) (g x - ga x) ∧
    (¬ s.dial.Admit b 220 x → Clear (6 * s.year.P 31) x p q)

structure Exchange (b : Ann K) (s : Slip) (g ga : Cloth K) (p : Prize K KC) (q : Plate K)
    (r : Hy (Ann ℝ)) (a : Hy (Almanac ℝ)) (G Ga : Hy (Cloth ℝ))
    (R : Hy (Prize ℝ ℂ)) (goal : Hy (Plate.Fn ℝ))
    (away : Hy ((Fin 4 → ℝ) → Prop)) : Prop where
  clock : Clock b s r a
  screen : Screen b s away
  compass : Compass
  metric : ModelsOn g G Set.univ
  token {x} {X : Hy (Fin 4 → ℝ)} : Out b s x → Reads x X →
    ∃ v, Reads v (Ga X) ∧ Price (s.f * s.page.v 234.25) (ga x - v)
  prize : p.Link R
  plate : ModelsOn q.target goal Plate.band

namespace Exchange

variable {b : Ann K} {s : Slip} {g ga : Cloth K} {p : Prize K KC} {q : Plate K}
  {r : Hy (Ann ℝ)} {a : Hy (Almanac ℝ)} {G Ga : Hy (Cloth ℝ)}
  {R : Hy (Prize ℝ ℂ)} {goal : Hy (Plate.Fn ℝ)}
  {away : Hy ((Fin 4 → ℝ) → Prop)}

theorem gaps (s : Slip) :
    s.f * s.page.v 233.5 < s.f * s.page.v 233.505 ∧
    s.f * s.page.v 233.505 < s.f * s.page.v 233.51 ∧
    s.f * s.page.v 233.51 < s.f * s.page.v 234.25 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr
      (s.page.lt (by decide +kernel) (by decide +kernel) (by decide +kernel))) s.year.f_pos

theorem outer_gaps (s : Slip) :
    5 * s.year.P 31 < 5.5 * s.year.P 31 ∧ 5.5 * s.year.P 31 < 6 * s.year.P 31 := by
  have h : 0 < s.year.P 31 :=
    mul_pos (mul_pos (mul_pos s.year.f_pos (Nat.cast_pos.mpr (s.year.menu.pos (by decide +kernel))))
      (pow_pos (pow_pos (by norm_num) _) _)) (pow_pos (by norm_num) _)
  constructor <;> exact mul_lt_mul_of_pos_right (by norm_num) h

variable (e : Exchange b s g ga p q r a G Ga R goal away)
include e

theorem down (h : Extra b s g ga p q) : Ev (SureR r a G Ga R goal away) := by
  unfold SureR
  refine ev_forall.mpr fun X => ev_imp.mpr fun hs => ?_
  obtain ⟨x, hx, o⟩ := e.clock.of_spot hs
  obtain ⟨hg, hp⟩ := h x o
  apply ev_and.mpr
  constructor
  · obtain ⟨v, hv, c⟩ := e.token o hx
    obtain ⟨-, f, l⟩ := gaps s
    have t := hg.sub_trans (c.mono l.le)
    have d := (e.metric (Set.mem_univ _) hx).sub hv
    filter_upwards [d.norm_lt_stepR (t.high f), e.clock.gauge_eq]
      with _ n a
    rw [a]; exact n.le
  · refine ev_imp.mpr fun ha => ?_
    have m := (hp (e.screen.shows o hx ha)).down
      e.compass e.prize e.plate hx (outer_gaps s).2
    filter_upwards [m, e.clock.outer_eq] with _ n a
    rwa [a]

theorem up (h : Ev (SureR r a G Ga R goal away)) {x}
    (hx : In b s x) (ha : Small s x) : SureAt b s g ga p q x := by
  have hx' := Reads.rep x
  have m := e.clock.spot hx ha hx'
  constructor
  · obtain ⟨v, hv, c⟩ := e.token (e.clock.out hx) hx'
    obtain ⟨l, f, n⟩ := gaps s
    refine Price.mono (Price.sub_trans ?_ (c.mono (f.trans n).le).sub_symm) l.le
    apply price_norm ((e.metric (Set.mem_univ _) hx').sub hv)
    filter_upwards [h, m, e.clock.gauge_eq] with _ h m a
    rw [← a]
    exact (h _ m).1
  · intro he
    refine Clear.mono (of_clearR e.compass e.prize e.plate hx' ?_) (outer_gaps s).1.le
    filter_upwards [h, m, e.clock.outer_eq, e.screen.goes hx hx' he] with _ h m a d
    rw [← a]
    exact (h _ m).2 d

end Exchange

end

/-!
## Extra accuracy: apertures, periods and chart

Geometric conditions needed to use the test. In particular we need a
reliable test in real variables for being out of a particular aperture.
Here we reduce that to a test on the pocket angle.
-/

open T.Glide Ultra

variable [Request] [Design] [Forecast] [Zoom]

/-- Geometric assumptions. -/
structure Scope (b : Ann K) (s : Slip) (w : ℝ) : Prop where
  regular : b.Regular w
  width : w ≤ s.x

namespace Scope

variable {b : Ann K} {s : Slip} {w : ℝ} {x : Fin 4 → K}
variable (h : Scope b s w)

theorem level (hx : Out b s x) : Price (s.x * 10) (b.level x) := by
  have n : 0 ≤ b.level x :=
    (mul_nonneg (by norm_num) (sq_nonneg _)).trans hx.1
  have p : Price (s.x * 10) (300 * s.dial.a) :=
    zero_add (s.x * 10) ▸ (Price.ofNat 300).mul (ExactPrice.mon _).price
  exact p.of_abs_le ((abs_of_nonneg n).le.trans (hx.2.trans (le_abs_self _)))

include h

theorem tube (hx : Out b s x) : x ∈ b.tube := by
  have f {z} (hz : Pos w z) : Low w z := by
    simpa only [neg_neg, inv_inv] using hz.inv.inv (inv_ne_zero hz.pos.ne')
  have l := ((f h.regular.a).mul (f h.regular.quiet)).div (Price.ofNat 2) (by norm_num)
  apply Door.tube h.regular
  have hi := (level hx).high (show w + w - 0 < s.x * 10 by linarith only [h.width, s.pos])
  have t := hi.abs_lt l
  apply le_of_lt
  rwa [abs_of_pos (half_pos (mul_pos h.regular.a.pos h.regular.quiet.pos))] at t

theorem small (hx : Out b s x) (hf : 0 < s.time.inherited)
    (t : |x 0| ≤ 8 / s.time.inherited) : Small s x := by
  have r := h.tube hx
  obtain ⟨d,l⟩ := h.regular.locus r
  obtain ⟨q, bq, eq⟩ := h.regular.onto r
  have ll := h.regular.longitude bq
  rw [eq] at ll
  have c : |AxK.cylrad x| < 10 := abs_lt.mpr (by
    obtain ⟨a,b⟩ := abs_lt.mp d
    constructor <;> linarith only [a,b])
  have m {y} (hy : |y| ≤ 1) : |AxK.cylrad x * y| < 10 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans_lt c
  have u : (10 : K) < 10 + 8 / s.time.inherited :=
    lt_add_of_pos_right _ (div_pos (by norm_num) hf)
  intro i
  fin_cases i
  · exact t.trans_lt (lt_add_of_pos_left _ (by norm_num))
  · exact ll.1.symm ▸ (m (K.abs_cos_le_one _)).trans u
  · exact ll.2.symm ▸ (m (K.abs_sin_le_one _)).trans u
  · exact (l.trans (by norm_num)).trans u

theorem shift_in (hx : In b s x) (t : K) : In b s (AxK.shiftT t x) := by
  unfold In Ann.level
  rw [h.regular.pitch_time]
  exact hx

theorem shift_ap (t : K) :
    s.dial.Admit b 200 (AxK.shiftT t x) ↔ s.dial.Admit b 200 x := by
  have a : AxK.rot 0 x = x := by
    simp only [AxK.rot, K.cos_zero, K.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
    funext i; fin_cases i <;> rfl
  simpa only [a] using
    (Dial.admit_shift (x := x) (d := s.dial) (t := 200) h.regular t 0)

end Scope

section

/-! ### Periodic extension -/

variable {b : Ann K} {s : Slip} {w : ℝ} {g ga : Cloth K} {p : Prize K KC} {q : Plate K}
  {r : Hy (Ann ℝ)} {a : Hy (Almanac ℝ)} {G Ga : Hy (Cloth ℝ)}
  {R : Hy (Prize ℝ ℂ)} {goal : Hy (Plate.Fn ℝ)}
  {away : Hy ((Fin 4 → ℝ) → Prop)}

omit [Request] [Design] [Forecast] in
theorem shiftT (t : K) (x : Fin 4 → K) :
    AxK.shiftT t x = x + Pi.single 0 t := by
  funext i
  fin_cases i
  · simp only [Pi.add_apply, Fin.zero_eta, Pi.single_eq_same]; rfl
  all_goals rw [Pi.add_apply, Pi.single_eq_of_ne (by decide), add_zero]; rfl

theorem Exchange.round (e : Exchange b s g ga p q r a G Ga R goal away)
    (c : Scope b s w) (h : Ev (SureR r a G Ga R goal away))
    {x} (hx : In b s x) (t : K)
    (ht : |x 0 + t| ≤ 8 / s.time.inherited)
    (hg : g (AxK.shiftT t x) = g x)
    (hga : ga (AxK.shiftT t x) = ga x)
    (hd : p.E (x + Pi.single 0 t) = p.E x)
    (hp : ∀ z ∈ Plate.band, p.graph (Plate.shift t z) = p.graph z)
    (hq : ∀ z ∈ Plate.band, q.target (Plate.shift t z) = q.target z) :
    SureAt b s g ga p q x := by
  have ht' := c.shift_in hx t
  have u := e.up h ht' (c.small (e.clock.out ht') e.clock.freq ht)
  constructor
  · simpa only [hg, hga] using u.1
  · intro n
    obtain ⟨f,l⟩ := u.2 (mt (c.shift_ap t).mp n)
    rw [shiftT, hd] at f
    refine ⟨f, fun ξ hv => ?_⟩
    have hz : (x, ξ) ∈ Plate.band := e.compass.paid ξ hv
    rw [← hp _ hz, ← hq _ hz]
    rw [shiftT] at l
    exact l ξ hv

end

/-! ### Angle-based screen -/

section

variable {b : Ann K} {s : Slip} {w : ℝ}
  {r : Hy (Ann ℝ)} {a : Hy (Almanac ℝ)}

omit [Zoom] in
def awayAngle (r : Ann ℝ) (u : ℝ → ℝ) (X : Fin 4 → ℝ) : Prop :=
  u (r.a * r.anyRaw X 3) < 1/2

theorem Scope.screen [Geo.Locate] (h : Scope b s w) (k : Clock b s r a)
    (v : K → K) (u : Hy (ℝ → ℝ)) (m : ModelsOn v u Set.univ)
    (inner : ∀ y, s.dial.Ap b 220 y → v y = 1)
    (outer : ∀ y, v y ≠ 0 → s.dial.Ap b 200 y) :
    Screen b s (awayAngle r u) := by
  have c : Reads (1/2 : K) (1/2 : Hy ℝ) :=
    Reads.one.div (.ofNat _) (by norm_num)
  constructor
  · intro x X i hx n
    obtain ⟨q, bq, rfl, fq⟩ := Geo.Locate.read h.regular.toRegular
      k.chart.toLink (h.tube (k.out i)) hx
    have z : v (b.a * q 3) = 0 := by_contra fun e =>
      n ((Dial.admit_chart h.regular bq).mpr (outer _ e))
    exact (m (Set.mem_univ _) (k.chart.a.mul (fq.apply 3))).ev_lt c (by rw [z]; norm_num)
  · intro x X i hx le adm
    obtain ⟨q, bq, rfl, fq⟩ := Geo.Locate.read h.regular.toRegular
      k.chart.toLink (h.tube i) hx
    have z := inner _ ((Dial.admit_chart h.regular bq).mp adm)
    have w := (m (Set.mem_univ _) (k.chart.a.mul (fq.apply 3))).le c
      (le.mono fun t => le_of_lt t)
    rw [z] at w
    norm_num at w

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Keel
