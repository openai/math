module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP.Shoal

/-!
# Actual-packet estimates: mixed norms on tokens

For the estimates on a core patch in ADS `yescape`. Gauges allow us
to do the bookkeeping *purely at the level of rates* with no
measurability worries and no tracking of error envelopes between
estimates. The bounds compose through sums (including internal sums),
all while retaining genuine L² envelopes dominating peaks at **all**
times. Then we pass from the high token estimates to suitable
mixed-norm estimates (in cabin coordinates) on single pieces; this
is what will feed our final estimates by summation.

* `tower`: spatial gauge measurements, aggregated by a sup in space
  and L² in time.
* `Rates`: given the core bounds we want a scalar field to meet
  (e.g. this could be the norm of a metric derivative), use a common
  speed across them and describe them as tests.
* Given adequate rates, conclude the tube estimates on the metric.
* `Rings`: mixed norms on raw fields. A token meets these requirements
  at the specified rate if it is high (uses core estimates), low
  or negligible (direct).
* Placement (`main_cell`, `distant`, `Docked.home`) lemma: handle
  the geometry of tile interactions and choose cells well adapted to
  the estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Years Ultra Set Filter Action RM Micro MeasureTheory
open Gauge (L2)
open scoped Years.TimePrice
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open FL

/-! ## Comparison by domination -/

abbrev Sheet := V 4 → ℝ
abbrev Test := Gauge Sheet

structure Solid (g : Test) : Prop extends g.Valid where
  dom {f h : Sheet} {r} (c : g f r) (d : ∀ y ∈ FL.box, |h y| ≤ |f y|) : g h r

def tap (y : V 4) : Test := Gauge.ofNorm.pull (· y)

def lane (t : ℝ) (D : Set (V 3)) : Test :=
  (L2 (volume.restrict D)).pull fun f x => f (vecT t x)

theorem tap_solid {y} (hy : y ∈ FL.box) : Solid (tap y) where
  toValid := Gauge.ofNorm_valid.pull (fun _ _ => rfl) (fun _ _ => rfl)
  dom c d := (d _ hy).trans c

theorem lane_solid {t D} (hd : ∀ᵐ x ∂volume.restrict D, vecT t x ∈ FL.box) :
    Solid (lane t D) where
  toValid := Gauge.L_valid.pull (fun _ _ => rfl) (fun _ _ => rfl)
  dom c d := Gauge.ball.ldom_ae c (hd.mono fun _ hx => d _ hx)

/-! ## Spatial gauges with L² temporal envelopes -/

/-- Measure the indicated gauge at each index in S. Use a single envelope,
required to cover every measurement; S needn't be measurable. -/
def tower (S : Set (V 4)) (g : V 4 → Test) : Test where
  ball f r := ∃ e : ℝ → ℝ, L2 volume e r ∧ ∀ y ∈ S, g y f (e (y 0))

section
variable {S : Set (V 4)} {g : V 4 → Test}

theorem tower_solid (p : ∀ y ∈ S, Solid (g y)) : Solid (tower S g) where
  dom c d :=
    let ⟨e, h, k⟩ := c
    ⟨e, h, fun y hy => (p y hy).dom (k y hy) d⟩
  nonneg _ _ := fun ⟨_, h, _⟩ => h.1
  mono _ _ _ := fun ⟨e, h, k⟩ w => ⟨e, h.lmono w, k⟩
  zero := ⟨0, .lzero, fun y hy => (p y hy).zero⟩
  add _ _ _ _ := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ =>
    ⟨_, h.ladd h', fun y hy => (p y hy).add (k y hy) (k' y hy)⟩
  smul a _ _ := fun ⟨e, h, k⟩ =>
    ⟨|a| • e, by simpa only [abs_abs] using Gauge.L_valid.smul |a| h,
      fun y hy => (p y hy).smul a (k y hy)⟩
  closed := by
    intro f r h
    let read (t : ℝ) := Gauge.all fun y : {y : V 4 // y ∈ S ∧ y 0 = t} => g y
    have v (t) : (read t).Valid := Gauge.all_valid fun y => (p y y.2.1).toValid
    have readout (t : ℝ) {e : ℝ → ℝ} (u : ∀ y ∈ S, g y f (e (y 0))) :
        read t f ‖e t‖ := by
      refine ⟨norm_nonneg _, ?_⟩
      rintro ⟨y, hy, rfl⟩
      exact (p y hy).mono (u y hy) (le_abs_self _)
    obtain ⟨_, -, ok⟩ := h _ (lt_add_one r)
    refine ⟨fun t => (read t).norm f, .lclosed ?_, fun y hy =>
      ((v _).self ⟨_, readout _ ok⟩).2 ⟨y, hy, rfl⟩⟩
    intro s hs
    obtain ⟨e, k, u⟩ := h s hs
    refine k.ldom fun t => ?_
    rw [Real.norm_of_nonneg ((v t).norm_nonneg f)]
    exact (v _).norm_le (readout _ u)
end

variable [Lab]

theorem build {S : Hy (Set (V 4))} {g : Hy (V 4 → Test)} {e : Hy (ℝ → ℝ)}
    {r : Hy ℝ} {f : Hy Sheet}
    (p : Ev (∀ y ∈ S, (g y).Valid))
    (fee : e ≲g[faint, L2 volume] r)
    (h : ∀ y : Hy (V 4), Ev (y ∈ S) → f ≲g[faint, g y] e (y 0)) :
    f ≲g[faint, tower S g] r := by
  obtain ⟨C, c, d, u⟩ := gbound_uniform (fun y => y ∈ S) g (fun _ => f)
    (fun y => e (y 0)) p h
  obtain ⟨s, k, o⟩ := fee
  refine ⟨C * s, ?_, by ugrow [c, o]⟩
  filter_upwards [d, u, k] with i d u k
  refine ⟨fun t => C * |e t|, k.lscale d.le ?_, u⟩
  exact fun t => by
    rw [Real.norm_of_nonneg (mul_nonneg d.le (abs_nonneg _))]
    exact le_rfl

theorem unbuild {S : Hy (Set (V 4))} {g : Hy (V 4 → Test)} {r : Hy ℝ} {f : Hy Sheet}
    (h : f ≲g[faint, tower S g] r) :
    ∃ e : Hy (ℝ → ℝ), (e ≲g[faint, L2 volume] r) ∧
      ∀ y : Hy (V 4), Ev (y ∈ S) → f ≲g[faint, g y] e (y 0) := by
  obtain ⟨s, d, w⟩ := h
  change Ev (∃ e : ℝ → ℝ, L2 volume e s ∧ ∀ y ∈ S, g y f (e (y 0))) at d
  obtain ⟨e, w'⟩ := ev_exists.mp d
  exact ⟨e, ⟨_, w'.mono (fun h => h.1), w⟩,
    fun _ y => .of_ball ((w'.and y).mono fun k => k.1.2 _ k.2)⟩

theorem scale {g : Hy Test} (p : Ev (Solid g)) {f f' : Hy Sheet} {a b : Hy ℝ}
    (h : f ≲g[faint, g] a)
    (d : ∀ y : Hy (V 4), Ev (y ∈ FL.box) → f' y ≲[faint] b * f y) :
    f' ≲g[faint, g] b * a := by
  obtain ⟨C, c, _, u⟩ := GRel.uniform (fun y => y ∈ FL.box) f' (fun y => b * f y) d
  obtain ⟨s, w, u'⟩ := h
  refine ⟨|C * b| * s, ?_, by ugrow [c, u']⟩
  filter_upwards [p, u, w] with i p u w
  refine p.dom (p.smul (C * b) w) (fun y hy => (u y hy).trans ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, abs_mul C]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

/-! ## A family of tests -/

abbrev Path := ℝ → V 3

def peak [UIdx] (q : Path) : Test := tower (FL.tube q) tap

def layer [UIdx] (q : Path) (t : ℝ) := lane t (FL.slice (FL.tube q) t)

def hintRegion [UIdx] (q : Path) (k : ℝ) (y : V 4) :=
  FL.slice (FL.tube q) (y 0) ∩ Metric.closedBall (space y) k⁻¹

def chip [UIdx] (q : Path) (k : ℝ) (y : V 4) : Test :=
  lane (y 0) (hintRegion q k y)

def mosaic [UIdx] (q : Path) (k : ℝ) : Test :=
  tower (FL.tube q) (chip q k)

theorem tap_in [UIdx] (q : Path) {y} (m : y ∈ FL.tube q) :
    Solid (tap y) := tap_solid m.1

abbrev sl [UIdx] (q t) := FL.slice (FL.tube q) t

theorem sl_meas [UIdx] (q t) : MeasurableSet (sl q t) := by
  change MeasurableSet ({x | ‖vecT t x‖ ≤ 0.00002} ∩
    {x | ‖space (vecT t x) - q (vecT t x 0)‖ ≤ _})
  have h : Continuous (vecT t) := continuous_pi fun i =>
    Fin.cases (motive := fun j => Continuous (fun x => vecT t x j))
      continuous_const (fun j => by simp only [vecT_succ]; exact continuous_apply j) i
  simp only [space_vecT, vecT_zero]
  exact (measurableSet_le h.norm.measurable measurable_const).inter
    (measurableSet_le (measurable_id.sub_const _).norm measurable_const)

theorem sl_ae [UIdx] (q t) :
    ∀ᵐ x ∂volume.restrict (sl q t), vecT t x ∈ FL.tube q :=
  ae_restrict_mem (sl_meas q t)

theorem hint_ae [UIdx] (q k y) :
    ∀ᵐ x ∂volume.restrict (hintRegion q k y), x ∈ hintRegion q k y :=
  ae_restrict_mem ((sl_meas ..).inter measurableSet_closedBall)

theorem layer_solid [UIdx] (q t) : Solid (layer q t) :=
  lane_solid ((sl_ae q t).mono fun _ m => m.1)

theorem chip_solid [UIdx] (q k y) : Solid (chip q k y) :=
  lane_solid ((hint_ae q k y).mono fun _ m => m.1.1)

/-- Admissible cell frequency, in normalized coordinates. -/
def Chop (k : Hy ℝ) : Prop := Ev (N ^ (0.25 : ℝ) ≤ k ∧ k ≤ Λ)

variable {k : Hy ℝ}

theorem Chop.pos (h : Chop k) : Ev (0 < k) := by unfold Chop at h; price [h]
theorem Chop.high (h : Chop k) : 1 ≺[faint] k := by unfold Chop at h; price [h, mf]

def pointRate [UIdx] (v : Bool) := if v then Λ else 1
def peakRate [UIdx] (v : Bool) := if v then √Λ else (√Λ)⁻¹

inductive Need : Bool → Hy Test → Hy ℝ → Prop
  | atPt (v : Bool) {y : Hy (V 4)} (h : Ev (y ∈ FL.box)) :
    Need v (tap y) (pointRate v)
  | crest (v : Bool) {q : Hy Path} (h : Ev (Walk q)) :
    Need v (peak q) (peakRate v)
  | mass {q : Hy Path} (h : Ev (Walk q)) (t : Hy ℝ) :
    Need true (layer q t) (√Λ)⁻¹
  | cells {q : Hy Path} {k : Hy ℝ} (h : Ev (Walk q)) (l : Chop k) :
    Need true (mosaic q k) k⁻¹

theorem Need.solid {v} {g : Hy Test} {s : Hy ℝ} (h : Need v @g @s) : Ev (Solid g) := by
  cases h with
  | atPt v y => exact y.mono (fun a => tap_solid a)
  | crest => exact .of_forall (tower_solid fun _ => tap_in _)
  | mass => exact .of_forall (layer_solid ..)
  | cells => exact .of_forall (tower_solid fun _ _ => chip_solid ..)

/-- For the value (false) or derivative (true) bounds, estimate the
given scalar field on the box in all the required norms simultaneously.
See the header. -/
def Rates (v : Bool) (a : Hy ℝ) (f : Hy Sheet) : Prop :=
  ∀ ⦃g : Hy Test⦄ ⦃s : Hy ℝ⦄, Need v @g @s → f ≲g[faint, g] a * s

namespace Rates

variable {v : Bool} {a a' : Hy ℝ} {f f' : Hy Sheet} {y : Hy (V 4)} {q : Hy Path}

theorem point (h : Rates v a f) (p : Ev (y ∈ FL.box)) :
    f y ≲[faint] a * pointRate v := by
  obtain ⟨s, k, w⟩ := h (.atPt _ p)
  change Ev (|f y| ≤ s) at k
  ugrow [k, w]

theorem crest (h : Rates v a f) (p : Ev (Walk q)) :
    f ≲g[faint, peak q] a * peakRate v := h (.crest _ p)

theorem mass (h : Rates true a f) (p : Ev (Walk q)) (t : Hy ℝ) :
    f ≲g[faint, layer q t] a * (√Λ)⁻¹ := h (.mass p t)

theorem cells (h : Rates true a f) (p : Ev (Walk q)) (l : Chop k) :
    f ≲g[faint, mosaic q k] a * k⁻¹ := h (.cells p l)

theorem mono (h : Rates v a f) (e : a ≲[faint] a') : Rates v a' f :=
  fun _ _ n => (h n).trans (e.mul (.refl _))

theorem add (h : Rates v a f) (g : Rates v a f') : Rates v a (f + f') :=
  fun _ _ n => EvValid.add (n.solid.mono fun s => s.toValid) (h n) (g n)

theorem scale (h : Rates v a f) (e : ∀ y : Hy (V 4), Ev (y ∈ FL.box) →
    f' y ≲[faint] a' * f y) : Rates v (a' * a) f' :=
  fun _ _ n => (QP.scale n.solid (h n) e).trans (by ugrow [])

theorem dom (h : Rates v a f) (e : ∀ y : Hy (V 4), Ev (y ∈ FL.box) →
    f' y ≲[faint] f y) : Rates v a f' := by
  apply (h.scale (a' := 1) ?_).mono (by ugrow [])
  simpa only [one_mul]

theorem sum {ι : Type} [Nonempty ι] {t : Hy (Finset ι)}
    (thin : ↑t.card ≲[faint] 1) (w : Hy (ι → Sheet))
    (h : ∀ i : Hy ι, Ev (i ∈ t) → Rates v a (w i)) :
    Rates v a (∑ i ∈ t, w i) := by
  intro g s n
  have k : EvValid g := n.solid.mono fun p => p.toValid
  obtain ⟨r, c, _, u⟩ := k.uniform_const (fun i => i ∈ t) w _ (fun i m => h i m n)
  refine ⟨(t.card : ℝ) * r, ?_, by ugrow [thin, c]⟩
  filter_upwards [k, u] with j v u
  simpa only [Finset.sum_const, nsmul_eq_mul] using v.sum u

end Rates

/-! ## Constructing rates -/

variable {v : Bool} {a : Hy ℝ} {f : Hy Sheet} {q : Hy Path} {y : Hy (V 4)}

theorem tap_bound : (f ≲g[faint, tap y] a) ↔ f y ≲[faint] a := by
  constructor
  · rintro ⟨s, k, w⟩
    change Ev (|f y| ≤ s) at k
    ugrow [k, w]
  · exact fun h => ⟨‖f y‖, .of_forall (le_refl _), by ugrow [h]⟩

theorem crest {e : Hy (ℝ → ℝ)} (fee : e ≲g[faint, L2 volume] a)
    (h : ∀ y : Hy (V 4), Ev (y ∈ FL.tube q) → f y ≲[faint] e (y 0)) :
    f ≲g[faint, peak q] a :=
  build (.of_forall fun _ m => (tap_in _ m).toValid) fee
    (fun y m => tap_bound.mpr (h y m))

theorem cells {e : Hy (ℝ → ℝ)} (fee : e ≲g[faint, L2 volume] a)
    (h : ∀ y : Hy (V 4), Ev (y ∈ FL.tube q) → f ≲g[faint, chip q k y] e (y 0)) :
    f ≲g[faint, mosaic q k] a :=
  build (.of_forall fun _ _ => (chip_solid ..).toValid) fee h

theorem lane_full {t : Hy ℝ} {D : Hy (Set (V 3))} {x : Hy (V 3)} {r : Hy ℝ}
    (p : Ev (0 ≤ r)) (m : Ev (MeasurableSet D)) (d : Ev (D ⊆ Metric.closedBall x r))
    (h : ∀ z : Hy (V 3), Ev (z ∈ D) → f (vecT t z) ≲[faint] a) :
    f ≲g[faint, lane t D] a * r ^ (1.5 : ℝ) := by
  let v : Hy (Measure (V 3)) := volume.restrict D
  have fin : Ev (IsFiniteMeasure v) :=
    d.mono fun g => isFiniteMeasure_restrict.mpr ((measure_mono g).trans_lt
      measure_closedBall_lt_top).ne
  have vol : Ev (0 ≤ v.real univ ∧ v.real univ ≤ (2 * r) ^ 3) := by
    filter_upwards [d, p] with i d p
    rw [show v.real univ = volume.real D by
      simp only [v, measureReal_def, Measure.restrict_apply_univ]]
    refine ⟨measureReal_nonneg, (measureReal_mono d measure_closedBall_lt_top.ne).trans ?_⟩
    rw [measureReal_def, Real.volume_pi_closedBall x p, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  change (fun z => f (vecT t z)) ≲g[faint, L2 v] _
  refine (GBound.lboundOn (r := a) fin _ (m.mono fun g => ae_restrict_mem g)
    (fun z mz => by ugrow [h z mz])).trans ?_
  change a * √_ ≲[faint] _
  ugrow [p, vol]

theorem cells_of_crest (l : Chop k) (c : f ≲g[faint, peak q] a * √k) :
    f ≲g[faint, mosaic q k] a * k⁻¹ := by
  obtain ⟨e, b, d⟩ := unbuild c
  apply cells (e := fun t => e t * k⁻¹ ^ (1.5 : ℝ))
  · exact (b.lscale (s := k⁻¹ ^ (1.5 : ℝ)) (fun t => by ugrow [])).trans (by ugrow [l.pos])
  intro y _
  apply lane_full (x := space y) (by ugrow [l.pos])
    (.of_forall ((sl_meas ..).inter measurableSet_closedBall))
    (.of_forall (fun g => g.2))
  intro z mz
  simpa only [vecT_zero] using (tap_bound.mp (d (vecT (y 0) z) (mz.mono fun g => g.1)))

abbrev Block (f : Hy Sheet) (a : Hy ℝ) : Prop :=
  ∀ y : Hy (V 4), Ev (y ∈ FL.box) → f y ≲[faint] a

theorem weak_crest (p : Block f a) : f ≲g[faint, peak q] a := by
  let t := Set.Icc (-1 : ℝ) 1
  apply crest (e := t.indicator fun _ => a)
  · refine GBound.lindicator ?_ (.of_forall measurableSet_Icc)
    refine (GBound.lbound (r := a) (.of_forall inferInstance) (fun _ => by ugrow [])).trans ?_
    ugrow []
  intro y m
  apply (p y (m.mono fun g => g.1)).trans
  refine .of_ev_eq (m.mono fun g => (indicator_of_mem (show y 0 ∈ t from ?_) (fun _ => a)).symm)
  exact abs_le.mp ((norm_le_pi_norm y 0).trans
    ((show ‖y‖ ≤ 0.00002 from g.1).trans (by norm_num)))

omit [Lab] in
theorem space_le (y : V 4) : ‖space y‖ ≤ ‖y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm y i.succ

theorem weak_mass (p : Block f a) (t : Hy ℝ) : f ≲g[faint, layer q t] a := by
  refine (lane_full (x := 0) (.of_forall zero_le_one)
    (.of_forall (sl_meas ..)) ?_ (fun z mz => p _ (mz.mono fun g => g.1))).trans (by ugrow [])
  refine .of_forall ?_
  intro i z m
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (space_vecT t z) ▸ (space_le (vecT t z)).trans
    ((show ‖_‖ ≤ 0.00002 from m.1).trans (by norm_num))

theorem easy (p : Block f (a * (√Λ)⁻¹)) : Rates v a f := by
  intro g s n
  cases n with
  | atPt v m =>
    exact tap_bound.mpr <| (p _ m).trans (by
      cases v <;> simp only [pointRate, Bool.false_eq_true, ↓reduceIte] <;> ugrow [lp, lf])
  | crest v _ =>
    exact (weak_crest p).trans (by
      cases v <;> simp only [peakRate, Bool.false_eq_true, ↓reduceIte] <;> ugrow [lp, lf])
  | mass => exact weak_mass p _
  | cells _ l =>
    exact cells_of_crest l ((weak_crest p).trans (by ugrow [l.pos, l.high, lp, lf]))

/-! ## Discharging FL hypotheses -/

private theorem peaks {b : Hy ℝ}
    (h : f ≲g[faint, peak q] a)
    (slack : a ≺[faint] b) (p : Ev (0 < b)) :
    Ev (Peaks (FL.tube q) f b) := by
  obtain ⟨r, u, k⟩ := h
  have le : Ev (r ≤ b) := by ugrow [k, slack, p]
  filter_upwards [u, le] with i u le
  obtain ⟨e, k, c⟩ := u
  obtain ⟨g, v, m, w⟩ := upgrade k
  exact ⟨g, m, w.llpNorm.trans le, fun y hy =>
    (le_abs_self _).trans ((show |f y| ≤ e (y 0) from c y hy).trans
      ((le_abs_self _).trans (v _)))⟩

private theorem rms_crest {dg : Hy (V 4 → Gradient)}
    (l : Chop k)
    (h : (fun y => ‖dg y‖) ≲g[faint, mosaic q k] a * k⁻¹) :
    rms (FL.tube q) dg k ≲g[faint, peak q] a * √k := by
  obtain ⟨s, u, c⟩ := h
  refine ⟨k ^ (1.5 : ℝ) * s, ?_, by ugrow [c, l.pos]⟩
  filter_upwards [u, l.pos] with i u p
  obtain ⟨e, b, w⟩ := u
  have kpos : 0 ≤ k ^ (1.5 : ℝ) := Real.rpow_nonneg p.le _
  refine ⟨_, Gauge.ball.lscale b kpos (g := (k ^ (1.5 : ℝ)) • e)
    (fun t => by rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg kpos]), ?_⟩
  intro y hy
  have v : L2 (volume.restrict (hintRegion q k y))
      (fun x => dg (vecT (y 0) x)) (e (y 0)) :=
    Gauge.ball.ldom (w y hy) (fun x => (norm_norm _).ge)
  change |rms _ _ _ _| ≤ _
  rw [rms, abs_of_nonneg (mul_nonneg kpos lpNorm_nonneg)]
  exact mul_le_mul_of_nonneg_left v.llpNorm kpos

/-- A little slack for the metric estimates. -/
abbrev win [UIdx] := N ^ (-eps / 4)

theorem win_small : win ≺[faint] tolerance := by
  unfold win tolerance
  price [mf]

theorem tolerance_p : Ev (0 < tolerance) := by unfold tolerance; price []

theorem win_p : Ev (0 < win) := by unfold win; price []

theorem win_c : win ≐[coarse] 1 := by unfold win; price [mc]

theorem win_kap : win ≺[faint] N ^ (-kap) := by unfold win; price [mf]

theorem win_f : win ≺[faint] 1 := by unfold win; price [mf]

theorem low_wins : Λ ^ (-0.55 : ℝ) ≲[faint] win * (√Λ)⁻¹ := by
  unfold win
  price [valid.floor, lp]

theorem tiny_rate
    (h : Block f (Λ ^ (-0.55 : ℝ))) : Rates v win f :=
  easy fun y m => (h y m).trans low_wins

theorem metered {g : Hy (V 4 → FM)}
    (val : Rates false win (fun y => ‖g y - ESU.eta‖))
    (first : Rates true win (fun y => ‖FL.grad g y‖)) :
    Ev ((∀ y ∈ FL.box, ‖g y - ESU.eta‖ ≤ tolerance) ∧
      ∀ q, Walk q → TubeControl Λ g q) := by
  apply Ev.and
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have p := val.point hy
    change _ ≲[faint] win * 1 at p
    ugrow [p, win_small, tolerance_p]
  refine ev_forall.mpr fun q => ev_imp.mpr fun h => ?_
  have u := peaks (val.crest h) (b := tolerance / √Λ) (by
    change win * (√Λ)⁻¹ ≺[faint] _
    ugrow [win_small, lp]) (by ugrow [tolerance_p, lp])
  have w := peaks (first.crest h) (b := tolerance * √Λ) (by
    change win * √Λ ≺[faint] _
    ugrow [win_small, lp]) (by ugrow [tolerance_p, lp])
  have area : Ev (∀ t, lpNorm (fun x => FL.grad g (vecT t x)) 2
      (volume.restrict (sl q t)) ≤ tolerance / √Λ) := by
    refine ev_forall.mpr fun t => ?_
    have d : (fun x => FL.grad g (vecT t x)) ≲g[faint, L2 (volume.restrict (sl q t))]
        win * (√Λ)⁻¹ :=
      GBound.lle (first.mass h t) (.of_forall fun _ => (norm_norm _).ge)
    ugrow [d.llpNorm, win_small, tolerance_p, lp]
  have cells : Ev (∀ k, N ^ (0.25 : ℝ) ≤ k → k ≤ Λ →
      Peaks (FL.tube q) (rms (FL.tube q) (FL.grad g) k) (tolerance * √k)) := by
    refine ev_forall.mpr fun k => ev_imp.mpr fun m => ev_imp.mpr fun n => ?_
    have l : Chop k := m.and n
    exact peaks (rms_crest l (first.cells h l)) (by ugrow [win_small, l.pos])
      (by ugrow [tolerance_p, l.pos])
  filter_upwards [u, w, area, cells] with i a b c d using ⟨a, b, c, d⟩

/-! ## Cabin geometry and reflection -/

open Null

/-- The inner-scale (core) case. -/
abbrev Inlet : Prop := Ev car.Core

theorem sharp (h : Inlet) : Ev car.Precise :=
  CabinAPI.precise valid h

theorem narrow (h : Inlet) : Ev (R ≤ m ^ (gam / 2)) :=
  CabinAPI.small valid h

abbrev hat [UIdx] := face hub

def send [UIdx] : S3 → S3 := if hat then id else S3.mirror
def inlet [UIdx] (p : ESU) : ESU := (p.1, send p.2)
def north [UIdx] := inlet hub

def post [UIdx] (y : V 4) := inlet (car.plot y)
def spray [UIdx] (x : V 3) := send (car.scatter x)
def bell [UIdx] (u : ℝ) := tick + R * u

theorem post_eq [UIdx] (y : V 4) : post y = (bell (y 0), spray (space y)) := by
  rw [post, CabinAPI.plot_eq]; rfl

theorem post_vec [UIdx] (t x) : post (vecT t x) = (bell t, spray x) := by
  rw [post_eq, vecT_zero, space_vecT]

theorem send_mp [UIdx] : MeasurePreserving send area3 area3 := by
  unfold send
  split
  · exact MeasurePreserving.id _
  · exact S3.area_mp_mirror

theorem send_abs [UIdx] (x y : S3) (i : Fin 4) :
    |((send x).1 - (send y).1) i| = |(x.1 - y.1) i| := by
  unfold send
  split
  · rfl
  rw [Pi.sub_apply, Pi.sub_apply]
  fin_cases i
  · exact congrArg _ (congrArg₂ _ (neg_neg (x.1 0)) (neg_neg (y.1 0)))
  · exact congrArg _ (congrArg₂ _ (neg_neg (x.1 1)) (neg_neg (y.1 1)))
  · exact congrArg _ (congrArg₂ _ (neg_neg (x.1 2)) (neg_neg (y.1 2)))
  · change |-x.1 3 - -y.1 3| = _
    rw [neg_sub_neg]
    exact abs_sub_comm ..

omit [Lab] in
theorem rad_mono {n} {x y : V n} (h : ∀ i, |x i| ≤ |y i|) :
    rad x ≤ rad y :=
  Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ =>
    by rw [← sq, ← sq (y i)]; exact sq_le_sq.mpr (h i)

theorem send_rad [UIdx] (x y : S3) :
    rad ((send x).1 - (send y).1) ≤ rad (x.1 - y.1) :=
  rad_mono (fun i => (send_abs x y i).le)

theorem send_dist [UIdx] (x y : S3) : dist (send x) (send y) ≤ dist x y := by
  change dist (send x).1 (send y).1 ≤ dist x.1 y.1
  rw [dist_eq_norm, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (send_abs x y i).trans_le (norm_le_pi_norm (x.1 - y.1) i)

theorem inlet_dist [UIdx] (p q : ESU) : dist (inlet p) (inlet q) ≤ dist p q :=
  max_le_max le_rfl (send_dist ..)

omit [Lab] in
theorem box_lite {y} (h : y ∈ FL.box) : ‖y‖ ≤ 1 := le_trans h (by norm_num)

theorem plot_dist [UIdx] (d : car.Precise) (p : 0 < R) {y} (m : y ∈ FL.box) :
    dist (car.plot y) hub ≤ 0.00004 * R := by
  apply (d.dist y (box_lite m)).trans
  change ‖y‖ ≤ 0.00002 at m
  price [p, m]

theorem cabin_dist (h : Inlet) (m : Ev (y ∈ FL.box)) :
    Ev (dist (car.plot y) hub ≤ 0.00004 * R) := by
  filter_upwards [sharp h, rp, m] with i d p m using plot_dist d p m

theorem post_dist (h : Inlet) (m : Ev (y ∈ FL.box)) :
    Ev (dist (post y) north ≤ 0.00004 * R) :=
  (cabin_dist h m).mono fun d => (inlet_dist ..).trans d

private theorem chord [UIdx] (d : car.Precise) {x x'} (m : ‖x‖ ≤ 1) (n : ‖x'‖ ≤ 1) :
    rad ((spray x).1 - (spray x').1) ≤ R * (1 + √R) * rad (x - x') :=
  (send_rad ..).trans (d.chord _ _ m n)

private theorem spray_dist [UIdx] (d : car.Precise) (p : 0 < R) (s : R ≤ 1)
    {x x'} (m : ‖x‖ ≤ 1) (n : ‖x'‖ ≤ 1) :
    dist (spray x) (spray x') ≤ 4 * R * ‖x - x'‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  apply (norm_le_rad _).trans ((chord d m n).trans _)
  have r := rad_le (x - x')
  norm_num only [Nat.cast_ofNat] at r
  calc
    _ ≤ R * (1 + √R) * (√3 * ‖x - x'‖) := by gcongr
    _ ≤ R * (1 + 1) * (2 * ‖x - x'‖) := by
      gcongr
      · exact Real.sqrt_le_one.mpr s
      · rw [Real.sqrt_le_iff]; norm_num
    _ = _ := by ring

/-- Use session estimates on any good cell on our center, with at least
our radius. -/
structure Anchorage (c : Hy Core.Cell) : Prop where
  cell : Core.Valid pan c
  fits : Ev (c.c = north ∧ R ≤ c.R)
  core : Inlet

variable {c : Hy Core.Cell}

theorem Anchorage.center (h : Anchorage c) : Ev (c.c = north) :=
  h.fits.mono fun f => f.1

theorem Anchorage.le (h : Anchorage c) : Ev (R ≤ c.R) :=
  h.fits.mono fun f => f.2

theorem Anchorage.zone (h : Anchorage c) (m : Ev (y ∈ FL.box)) :
    Ev (post y ∈ c.zone) := by
  filter_upwards [h.center, h.le, post_dist h.core m, rp] with i e le d p
  apply (cdist_le_dist ..).trans
  rw [e]
  price [le, d, p]

theorem Anchorage.gear (h : Anchorage c) : c.P ≐[faint] pitch := by
  ugrow [h.cell.gear, clocks]

section
omit [Lab]

def snip (x : V 3) : V 3 :=
  fun i => Set.projIcc (-1) 1 (by norm_num) (x i)

private theorem snip_unit (x) : ‖snip x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    abs_le.mpr (Set.projIcc _ _ _ (x i)).property

private theorem snip_abs (x y) (i) :
    |(snip x - snip y) i| ≤ |(x - y) i| := by
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Pi.sub_apply, snip] using
    (LipschitzWith.projIcc (by norm_num : (-1 : ℝ) ≤ 1)).dist_le_mul (x i) (y i)

private theorem snip_rad (x y) : rad (snip x - snip y) ≤ rad (x - y) :=
  rad_mono (snip_abs x y)

private theorem snip_norm {x} (m : ‖x‖ ≤ 1) (y) : ‖x - snip y‖ ≤ ‖x - y‖ := by
  have e : snip x = x := by
    funext i
    unfold snip
    rw [Set.projIcc_of_mem _ (show x i ∈ Icc (-1) 1 from
      abs_le.mp ((norm_le_pi_norm x i).trans m))]
  conv_lhs => rw [← e]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (snip_abs x y i).trans (norm_le_pi_norm (x - y) i)
end

def lanePath [UIdx] (q : Path) (t : ℝ) :=
  spray (snip (q ((t - tick) / R)))

theorem Anchorage.admits (h : Anchorage c) (w : Ev (Walk q)) :
    Core.Admits c (lanePath q) := by
  have thin : Ev (√R ≤ N ^ (-cross₂)) := by
    unfold cross₂
    price [narrow h.core, rp]
  filter_upwards [w, thin, rp, sharp h.core] with i w thin p d t ht t' ht'
  change |t - clock c.c| ≤ 0.001 * c.R at ht
  change |t' - clock c.c| ≤ 0.001 * c.R at ht'
  apply (chord d (snip_unit _) (snip_unit _)).trans
  apply (mul_le_mul_of_nonneg_left ((snip_rad ..).trans (w ..)) (by positivity)).trans
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos p,
    show R * (1 + √R) * (|t - t'| / R) = |t - t'| + |t - t'| * √R by field_simp]
  apply add_le_add
  · exact le_mul_of_one_le_left (abs_nonneg _) (by split <;> norm_num)
  · have dt : |t - t'| ≤ c.R := by price [ht, ht']
    exact mul_le_mul_of_nonneg dt thin (abs_nonneg _) ((Real.sqrt_nonneg _).trans thin)

theorem Anchorage.view (h : Anchorage c) (m : Ev (y ∈ FL.tube q)) :
    Ev (bell (y 0) ∈ c.times ∧
      spray (space y) ∈ c.viewport (lanePath q) (bell (y 0))) := by
  have distH := post_dist h.core (m.mono fun m => m.1)
  have edge : Ev (4 * R * N ^ (-0.01 : ℝ) ≤ c.R * N ^ (-cross₂) / 2) := by
    unfold cross₂; price [rp, h.le]
  filter_upwards [m, distH, h.center, h.le, rp, rs, sharp h.core, edge] with i m d e le p s h k
  have d' : dist (post y) c.c ≤ 0.0002 * c.R :=
    e.symm ▸ d.trans (by price [le, p])
  rw [post_eq, Prod.dist_eq, max_le_iff] at d'
  refine ⟨d'.1, d'.2, ?_⟩
  rw [lanePath, bell, add_sub_cancel_left, mul_div_cancel_left₀ _ p.ne']
  have a := (space_le y).trans (box_lite m.1)
  apply (spray_dist h p s a (snip_unit _)).trans
  exact le_trans (mul_le_mul_of_nonneg_left ((snip_norm a _).trans m.2) (by positivity)) k

/-! ## Cabin changes of variables -/

private abbrev patch [UIdx] := car.s.sp
private abbrev base [UIdx] := space car.seat
private abbrev start [UIdx] := (patch.freq base)ᵀ
private abbrev density [UIdx] := (patch.half base) ^ 2

private def affine [UIdx] (x : V 3) := base + R • (start *ᵥ x)

private theorem affine_meas [UIdx] : Measurable affine := by
  apply Continuous.measurable
  unfold affine
  fun_prop

private theorem affine_map [UIdx] (p : 0 < R) :
    volume.map affine = ENNReal.ofReal (density * (R ^ 3)⁻¹) • volume := by
  have h : start.det * (patch.cot base).det = 1 := by
    unfold start
    rw [Matrix.det_transpose, ← Matrix.det_mul, SPatch.freq_cot, Matrix.det_one]
  have n : start.det ≠ 0 := left_ne_zero_of_mul_eq_one h
  change volume.map ((fun x => base + R • x) ∘ (Matrix.toLin' start)) = _
  rw [← Measure.map_map (by fun_prop) (LinearMap.continuous_of_finiteDimensional _).measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi n, Measure.map_smul (hf := by fun_prop),
    shift_map _ p, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), inv_eq_of_mul_eq_one_right h, SPatch.det_cot]

theorem radius_f (h : Inlet) : R ≺[faint] 1 := by price [narrow h, rp, mf]

private theorem base_mem : Ev (‖base‖ ≤ 0.1) :=
  valid.shape.mono fun h => (space_le _).trans h.seat

private theorem bx : Ev (‖base‖ ≤ 25 / 64) := base_mem.mono fun h => h.trans (by norm_num)

private theorem density_p : Ev (0 ≤ density) := .of_forall (sq_nonneg _)

private theorem density_small : density ≲[faint] 1 := by
  have := (SPatch.jet_half patch faint bx 0).val
  unfold density
  ugrow [this]

private theorem affine_mem (h : Inlet) {x : Hy (V 3)} (m : Ev (‖x‖ ≤ 1)) :
    Ev (affine x ∈ chartBox) := by
  have u := (SPatch.jet_freq patch faint bx 0).val
  have a : ‖R • (start *ᵥ x)‖ ≺[faint] 1 := by
    have s : ‖start‖ ≲[faint] 1 := by simpa only [start, Matrix.norm_transpose] using u
    change ‖R • (matCL 3 3).toContinuousLinearMap start x‖ ≺[faint] 1
    vgrow [s, m, radius_f h]
  have b : Ev (‖R • (start *ᵥ x)‖ ≤ 1 / 8) := by ugrow [a]
  filter_upwards [b, base_mem] with i b m
  rw [chartBox, Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le ..).trans ((add_le_add m b).trans (by norm_num))

private theorem sprayed [UIdx] (x) : spray x = send (patch.pt (affine x)) := by
  rw [spray, CabinAPI.scatter_eq]; rfl

/-- Change spatial variables. -/
theorem measure_lane (h : Inlet)
    {t : Hy ℝ} {D : Hy (Set (V 3))} {T : Hy (Set S3)} {g : Hy (ESU → ℝ)}
    (m : Ev (MeasurableSet T))
    (d : ∀ x : Hy (V 3), Ev (x ∈ D) → Ev (‖x‖ ≤ 1 ∧ spray x ∈ T))
    (u : (fun z => g (bell t, z)) ≲g[faint, L2 (area3.restrict T)] a) :
    (fun y => g (post y)) ≲g[faint, lane t D] R ^ (-1.5 : ℝ) * a := by
  have v : (fun z => g (bell t, send z))
      ≲g[faint, L2 (area3.restrict (send ⁻¹' T))] a :=
    u.lmap (.of_forall send_mp.measurable.aemeasurable)
      (m.mono fun p => (send_mp.restrict_preimage p).map_eq.le)
  change (fun x => g (post (vecT t x))) ≲g[faint, L2 _] _
  simp only [post_vec, sprayed]
  refine (transfer v (d := density * (R ^ 3)⁻¹) (by ugrow [density_p, rp])
    (.of_forall (fun [_] => affine_meas))
    (rp.mono fun p => (affine_map p).le) (m.mono fun p => send_mp.measurable p)
    (ev_forall.mpr fun x => ev_imp.mpr fun mx => ?_)).trans ?_
  · exact (affine_mem h ((d x mx).mono fun v => v.1)).and
      ((d x mx).mono fun v => by rw [mem_preimage, ←sprayed]; exact v.2)
  · ugrow [density_p, density_small, rp]

theorem measure_bell {e : Hy (ℝ → ℝ)} (h : e ≲g[faint, L2 volume] a) :
    (fun t => e (bell t)) ≲g[faint, L2 volume] √(R⁻¹) * a := by
  apply h.lmap_scale (by ugrow [rp])
    (.of_forall (by unfold bell; fun_prop))
  filter_upwards [rp] with i p
  change volume.map ((tick + ·) ∘ (R * ·)) ≤ _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left p.ne',
    Measure.map_smul (hf := by fun_prop), map_add_left_eq_self, abs_of_pos (inv_pos.mpr p)]

/-! ## Meters on pieces of the representative -/

def drum [UIdx] (v : Bool) (z : RawField) (y : V 4) : ℝ :=
  if v then ‖toFn z (post y)‖ else ‖toFn (projectConn z) (post y)‖

def fee [UIdx] (v : Bool) (a : ℝ) : ℝ :=
  if v then a / R else a

/-- Core rates on the physical field and connection. For the latter we need
the pointwise and L²-in-time peak bounds; on the former (scaled by
the cabin radius) we need all four types of derivative estimates.
Everything is tested on `post`, which postcomposes the cabin plot with
a fixed reflection in the southern case. -/
def Rings (a : Hy ℝ) (z : Hy RawField) : Prop :=
  ∀ v : Bool, Rates v (fee v a) (drum v z)

theorem drum_pos [UIdx] (v z y) : 0 ≤ drum v z y := by cases v <;> exact norm_nonneg _

variable {a' : Hy ℝ} {z z' : Hy RawField}

theorem Rings.mono (h : Rings a z) (m : a ≲[faint] a') : Rings a' z :=
  fun v => (h v).mono (by
    cases v <;> simp only [fee, Bool.false_eq_true, ↓reduceIte] <;> ugrow [m, rp])

theorem Rings.congr (h : Rings a z) (e : Ev (z = z')) : Rings a z' :=
  fun v => (h v).dom fun y _ => .of_ev_eq (e.mono fun g => congrArg (drum v · y) g.symm)

theorem Rings.zero : Rings a 0 := by
  intro v
  apply easy
  intro y _
  cases v <;>
    simp only [drum, Bool.false_eq_true, ↓reduceIte, map_zero, Pi.zero_apply, norm_zero] <;>
    exact .zero

theorem Rings.add (h : Rings a z) (m : Rings a z') : Rings a (z + z') := by
  intro v
  refine ((h v).add (m v)).dom fun y _ => .of_le (.of_forall (drum_pos ..)) (.of_forall ?_)
  cases v <;> intro <;> simp only [Pi.add_apply, drum, Bool.false_eq_true, ↓reduceIte, map_add] <;>
    exact norm_add_le ..

theorem Rings.smul (h : Rings a z) (b : Hy ℝ) : Rings (b * a) (b • z) := by
  intro v
  refine ((h v).scale (a' := b) ?_).mono ?_
  · intro y _
    cases v <;> simp only [drum, Bool.false_eq_true, ↓reduceIte,
      LinearMap.map_smul_of_tower, Pi.smul_apply, norm_smul] <;> ugrow []
  · cases v <;> simp only [fee, Bool.false_eq_true, ↓reduceIte] <;> ugrow [rp]

theorem Rings.sum {ι : Type} [Nonempty ι] {t : Hy (Finset ι)}
    (thin : ↑t.card ≲[faint] 1) (w : Hy (ι → RawField))
    (h : ∀ i : Hy ι, Ev (i ∈ t) → Rings a (w i)) :
    Rings a (∑ i ∈ t, w i) := by
  intro v
  refine (Rates.sum thin (fun i => drum v (w i)) (fun i p => h i p v)).dom fun y _ =>
    .of_le (.of_forall (drum_pos ..)) (.of_forall ?_)
  cases v <;> intro <;> simp only [drum, Bool.false_eq_true, ↓reduceIte, map_sum, Finset.sum_apply]
  · exact norm_sum_le ..
  · exact norm_sum_le ..

/-! ## Listening for a single token -/

open Classical in
/-- Use the gain if available. -/
def toll (gain : Prop) [UIdx] := if gain then N ^ (-eps) else 1

variable {gain : Prop}

theorem toll_p (g) : Ev (0 < toll g) := by
  by_cases h : g <;> simp only [toll, h, ↓reduceIte] <;> price []

theorem toll_low (g) : N ^ (-eps) ≲[faint] toll g := by
  by_cases h : g <;> simp only [toll, h, ↓reduceIte] <;> price []

theorem toll_high (g) : toll g ≲[faint] 1 := by
  by_cases h : g <;> simp only [toll, h, ↓reduceIte] <;> price []

theorem toll_c (g) : toll g ≐[coarse] 1 := by
  by_cases h : g <;> simp only [toll, h, ↓reduceIte] <;> price [mc]

private theorem paying (h : Core.Cost gain a a') :
    a ≲[faint] toll gain * a' := by
  by_cases g : gain
  · apply (h.improved g).trans
    unfold nullGain
    price [toll_low gain]
  · simpa only [toll, g, ↓reduceIte, one_mul] using h.bound

abbrev loud [UIdx] (p : ℝ) (z : RawField) : Sheet :=
  fun y => fieldMag p z (post y)

variable {p : Hy ℝ}

theorem drum_le [UIdx] {p : ℝ} (p0 : 0 < p) (z y) :
    drum true z y ≤ fieldMag p z (post y) ∧ p * drum false z y ≤ fieldMag p z (post y) := by
  unfold fieldMag
  exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_right (mul_nonneg p0.le (norm_nonneg _))),
    le_add_of_nonneg_left (by positivity)⟩

structure Song (c : Hy Core.Cell) (p : Hy ℝ) (z : Hy RawField)
    (gain : Prop) (tied : Bool) : Prop extends Anchorage c where
  pos : Ev (0 < p)
  high : p ≲[faint] pitch
  hear : Core.TokenEstimate c p z tied gain
  cont : Ev (Continuous (fieldMag p z))

namespace Song

variable {tied : Bool} (h : Song c p z gain tied)
include h

private theorem volume_pt : Block (loud p z) (toll gain * p ^ 2) :=
  fun _ m => paying (h.hear.point (h.zone m))

private theorem swell (w : Ev (Walk q)) :
    loud p z ≲g[faint, peak q] toll gain * p * pitch / √Λ := by
  obtain ⟨e, m, u, b⟩ := h.hear.tube_peak (h.admits w)
  refine (crest (measure_bell (GBound.lof_lpNorm m (paying u))) ?_).trans ?_
  · intro y my
    refine .of_le ?_ ?_
    · exact h.pos.mono fun p => (drum_pos ..).trans (drum_le p _ _).1
    · filter_upwards [b, h.view my] with i b v
      rw [loud, post_eq]
      exact b _ v.1 _ v.2
  · ugrow [lam, rp, pp, h.cell.pos, h.gear]

private theorem sb (t : Hy ℝ) (T : Hy (Set S3)) :
    Ev (MemLp (fun x => fieldMag p z (bell t, x)) 2 (area3.restrict T)) :=
  h.cont.mono fun g => (g.comp (continuous_const.prodMk continuous_id')).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit h in
private theorem sl_lite [UIdx] {q t x} (m : x ∈ sl q t) : ‖x‖ ≤ 1 := by
  simpa only [space_vecT] using (space_le _).trans (box_lite m.1)

private theorem layer_cost (w : Ev (Walk q)) (t : Hy ℝ) :
    loud p z ≲g[faint, layer q t] toll gain * pitch / R * (√Λ)⁻¹ := by
  have visit {x : Hy (V 3)} (m : Ev (x ∈ sl q t)) :
      Ev (bell t ∈ c.times ∧ spray x ∈ c.viewport (lanePath q) (bell t)) := by
    simpa only [vecT_zero, space_vecT] using h.view (y := vecT t x) m
  by_cases b : Ev (bell t ∈ c.times)
  · have v := paying (h.hear.tube_slice (h.admits w) b)
    exact (measure_lane h.core (.of_forall
        (measurableSet_closedBall.inter measurableSet_closedBall))
      (fun x m => (m.mono fun p => sl_lite p).and ((visit m).mono fun p => p.2))
      (GBound.lof_lpNorm (h.sb _ _) v)).trans (by ugrow [lam, rp, pp, h.pos, h.high])
  refine (lane_full (x := 0) (a := 0) (.of_forall zero_le_one)
    (.of_forall (sl_meas ..)) ?_ ?_).trans (by ugrow [])
  · exact .of_forall fun m => by rw [Metric.mem_closedBall, dist_zero_right]; exact sl_lite m
  exact fun _ m => (b ((visit m).mono fun g => g.1)).elim

private abbrev ratio [UIdx] (k : ℝ) := k / (4 * R)

private theorem ratio_high (l : Chop k) : Core.High c (ratio k) where
  one_le := by unfold ratio; ugrow [l.high, l.pos, rp, rs]
  low := by
    have : N ^ (0.9 * dFlat) ≲[faint] k := by
      unfold dFlat
      unfold Chop at l
      price [l]
    unfold ratio
    ugrow [this, rp, h.le]
  high := by
    have : Ev (k ≤ Λ) := Ev.mono l fun e => e.2
    unfold ratio
    ugrow [lam, rp, l.pos, this, h.gear]

private theorem chip_ball (l : Chop k) (m : Ev (y ∈ FL.tube q))
    (x : Hy (V 3)) (mx : Ev (x ∈ hintRegion q k y)) :
    Ev (‖x‖ ≤ 1 ∧ spray x ∈ Metric.closedBall (spray (space y)) (ratio k)⁻¹) := by
  filter_upwards [sharp h.core, rp, rs, l.pos, m, mx] with i d p s kp m mx
  have unit := sl_lite mx.1
  have dist : ‖x - space y‖ ≤ k⁻¹ := by rw [← dist_eq_norm]; exact mx.2
  refine ⟨unit, (spray_dist d p s unit ((space_le _).trans (box_lite m.1))).trans ?_⟩
  rw [ratio, inv_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left dist (by positivity)

private theorem mosaic_cost (w : Ev (Walk q)) (l : Chop k) :
    loud p z ≲g[faint, mosaic q k] toll gain * pitch / R * k⁻¹ := by
  have r : Ev (ratio k = k / (4 * R)) := .of_forall rfl
  have rpos : Ev (0 < ratio k) := by ugrow [r, l.pos, rp]
  by_cases m : Ev (ratio k ≤ p)
  · obtain ⟨e, me, cost, b⟩ := h.hear.tube_rms (h.admits w) (h.ratio_high l) m
    apply cells (e := fun t => k ^ (-1.5 : ℝ) * e (bell t))
    · refine ((measure_bell (GBound.lof_lpNorm me (paying cost))).lscale (s := k ^ (-1.5 : ℝ))
        (fun _ => by ugrow [])).trans ?_
      ugrow [r, l.pos, rp, h.gear]
    intro y my
    let u := (b.and (h.view my)).mono fun g => g.1 _ g.2.1 _ g.2.2
    unfold Core.ballRms at u
    refine (measure_lane h.core (.of_forall measurableSet_closedBall)
      (h.chip_ball l my) (GBound.lof_lpNorm (h.sb _ _) (.of_le (.of_forall lpNorm_nonneg)
        (y := e (bell (y 0)) / (ratio k * √(ratio k))) ?_))).trans ?_
    · exact (u.and rpos).mono fun ⟨v, w⟩ => (le_div_iff₀' (by positivity)).mpr v
    · ugrow [r, l.pos, rp]
  · have m' : Ev (p < ratio k) := (ev_not.mpr m).mono fun v => not_le.mp v
    exact cells_of_crest l ((h.swell w).trans (by
      have : Ev (k ≤ Λ) := Ev.mono l fun v => v.2
      ugrow [r, m', l.pos, rp, lp, h.pos, this]))

private theorem raw : Rates true (toll gain * pitch / R) (loud p z) := by
  intro g s n
  cases n with
  | atPt _ m =>
    refine tap_bound.mpr ((h.volume_pt _ m).trans ?_)
    change _ ≲[faint] _ * Λ
    ugrow [lam, rp, h.high]
  | crest _ w =>
    refine (h.swell w).trans ?_
    change _ ≲[faint] _ * √Λ
    ugrow [lam, rp, lp, h.high]
  | mass w => exact h.layer_cost w _
  | cells w l => exact h.mosaic_cost w l

private theorem conn : Rates false (toll gain * pitch * p) (loud p z) := by
  intro g s n
  cases n with
  | atPt _ m =>
    refine tap_bound.mpr ((h.volume_pt _ m).trans ?_)
    change _ ≲[faint] _ * 1
    ugrow [h.high]
  | crest _ w =>
    refine (h.swell w).trans ?_
    change _ ≲[faint] _ * (√Λ)⁻¹
    ugrow []

theorem rings : Rings (toll gain * pitch) z := by
  rintro (_|_)
  · change Rates _ (toll gain * pitch) _
    refine (h.conn.scale (a' := p⁻¹) ?_).mono (by ugrow [h.pos])
    exact fun y _ => .of_le (.of_forall (drum_pos ..))
      (h.pos.mono fun g => (le_inv_mul_iff₀ g).mpr (drum_le g _ _).2)
  · exact h.raw.dom fun y _ => .of_le (.of_forall (drum_pos ..))
      (h.pos.mono fun g => (drum_le g _ _).1)

end Song

private theorem loud_cont (hf : Ev (FinSupp z)) : Ev (Continuous (fieldMag p z)) := by
  obtain ⟨_, u, _⟩ := ExtractionCost.phase_smooth.shift.bound 3
  obtain ⟨_, v, _⟩ := ExtractionCost.conn_smooth.shift.bound 3
  filter_upwards [hf, u, v] with i h a b
  exact ((continuous_toFn (h.fits _)).norm.add
    (continuous_toFn (a.ap (h.fits _).choose_spec).fits).norm).add
    (continuous_const.mul (continuous_toFn (b.ap (h.fits _).choose_spec).fits).norm)

theorem sound_token {tied : Bool} (anchor : Anchorage c)
    (band : Core.High c p)
    (token : Core.Token pan c @p @z tied gain)
    (hf : Ev (FinSupp z)) : Rings (toll gain * pitch) z :=
  Song.rings (c := c) (p := p) (tied := tied) ⟨anchor,
    band.one_le.mono (fun u => zero_lt_one.trans_le u),
    band.high.trans anchor.gear.1,
    (Core.SessionAPI.estimates anchor.cell).token token,
    loud_cont hf⟩

/-! ## Easier listening tests -/

/-- Low rescaled frequency. -/
def Low (p : Hy ℝ) : Prop :=
  p * R ≲[faint] N ^ dFlat

private theorem low_budget (l : Low p) (g) :
    p ≲[faint] toll g * pitch * (√Λ)⁻¹ ∧
    p ^ 2 ≲[faint] toll g * pitch / R * (√Λ)⁻¹ := by
  unfold Low dFlat at l
  price [l, toll_low g, valid.floor, lam, rp, lp]

theorem sound_low (l : Low p)
    (raw : Block (drum true z) (p ^ 2)) (conn : Block (drum false z) p)
    (g) : Rings (toll g * pitch) z := by
  rintro (_|_)
  · exact easy fun y m => (conn y m).trans (low_budget l g).1
  · exact easy fun y m => (raw y m).trans (low_budget l g).2

private theorem drums (pos : Ev (0 < p)) (y : Hy (V 4)) :
    Ev (0 ≤ drum true z y ∧ drum true z y ≤ loud p z y ∧
      0 ≤ drum false z y ∧ p * drum false z y ≤ loud p z y) :=
  pos.mono fun r => ⟨drum_pos .., (drum_le r _ _).1, drum_pos .., (drum_le r _ _).2⟩

theorem sound_low_loud (l : Low p) (pos : Ev (0 < p)) (h : Block (loud p z) (p ^ 2)) (g) :
    Rings (toll g * pitch) z :=
  sound_low l (fun y m => by ugrow [h y m, @drums _ z p pos y])
    (fun y m => by ugrow [h y m, @drums _ z p pos y, pos]) _

theorem sound_zero (h : ∀ v (y : Hy (V 4)), Ev (y ∈ FL.box) →
    drum v z y ≺[coarse] 1) (g) : Rings (toll g * pitch) z := by
  intro v
  apply easy
  intro y m
  have u := h v y m
  cases v <;> simp only [fee, Bool.false_eq_true, ↓reduceIte] <;>
    ugrow [u, fc, toll_c g, pc, rc, lc, lp]

theorem sound_zero_loud (pos : Ev (1 ≤ p))
    (h : ∀ y : Hy (V 4), Ev (y ∈ FL.box) → loud p z y ≺[coarse] 1)
    (g) : Rings (toll g * pitch) z := by
  apply sound_zero
  intro v y m
  have w := @drums _ z p (by ugrow [pos]) y
  cases v <;> ugrow [w, pos, h y m]

/-! ## Placing the cells -/

theorem north_z [UIdx] : ESU.z north = |ESU.z hub| := by
  unfold north inlet send hat face
  by_cases h : 0 ≤ ESU.z hub
  · rw [abs_of_nonneg h, decide_eq_true h, ite_eq_left rfl]; rfl
  · rw [abs_of_neg (not_le.mp h), decide_eq_false h, ite_eq_right Bool.false_ne_true]; rfl

theorem hub_pole (h : Inlet) : Ev (0.9 < |ESU.z hub|) :=
  ((sharp h).and rp).mono fun g => g.1.pole _ (Metric.mem_closedBall_self g.2.le)

theorem north_pole (h : Inlet) : Ev (0.9 < ESU.z north) := by
  simpa only [north_z] using hub_pole h

theorem post_pole (h : Inlet) (m : Ev (y ∈ FL.box)) : Ev (0.8 < ESU.z (post y)) := by
  price [post_dist h m, rs, north_pole h,
    show Ev (|ESU.z (post y) - ESU.z north| ≤ dist (post y) north) from .of_forall (z_lip ..)]

open Leak (width)
open Leak.Rays

omit [Lab] in
theorem mirror_width (q : ESU) : width (ESU.mirror q) = width q := by
  have e : S3.xyz (ESU.mirror q).2 = S3.xyz q.2 := by
    funext i
    fin_cases i <;> exact neg_neg (S3.xyz q.2 _)
  rw [width, width, e]; rfl

abbrev beam [UIdx] := width hub

theorem north_width [UIdx] : width north = beam := by
  unfold north inlet send
  split
  · rfl
  · exact mirror_width _

theorem beam_le : Ev (beam ≤ 4 * R) := valid.shape.mono fun g => g.width

def seat [UIdx] (s : Patch) (r : ℝ) : Core.Cell := ⟨north, s, r, freq⟩

private abbrev BaseCase (r : Hy ℝ) : Prop :=
  r * pitch ≲[faint] N ∨ Ev (0.08 * r ≤ beam)

private abbrev Chart (s : Hy Patch) : Prop :=
  Ev (s.valid north ∧ ‖s.focus north‖ ≤ 0.11)

private theorem base_case : BaseCase R := by
  rcases valid.annulus with a|a
  · exact Or.inl a
  · right
    change Ev (R ≤ 10 * beam) at a
    price [a, rp]

private theorem anchor (h : Inlet) {r : Hy ℝ} (le : Ev (R ≤ r))
    (base : BaseCase r) {s : Hy Patch} (chart : Chart s) :
    Anchorage (seat s r) := by
  have short : r ≲[faint] R := by
    rcases base with a|a
    · ugrow [a, pp, lam, valid.floor]
    · price [a, beam_le, rp, le]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, freq_p, ⟨.rfl, .rfl⟩, ?_, chart, ?_⟩,
    Ev.and (.of_forall rfl) le, h⟩
  · change Ev (0 < r ∧ r ≤ 1)
    ugrow [rp, le, short, radius_f h]
  · change arc instant tick ≲ _
    have l : Ev (0 ≤ arc instant tick ∧ arc instant tick ≤ |instant - tick|) :=
      .of_forall ⟨abs_nonneg _, arc_le ..⟩
    price [l, marked]
  · change N ≲[faint] r * freq
    ugrow [rp, le, valid.floor, lam, clocks]
  · change Ev (width north ≤ 8 * r)
    simp only [north_width]
    price [beam_le, rp, le]
  · rcases base with a|a
    · left; change r * freq ≲[faint] N
      ugrow [a, clocks]
    · right; change Ev (0.08 * r ≤ width north)
      simpa only [north_width]
  · change r * freq ≲[faint] _
    have : Λ ≲[faint] N ^ (Bcore + 2) := by
      change Ev (Λ ≤ N ^ (Bcore + 1)) at h
      unfold Bcore at h ⊢
      price [h, lp]
    ugrow [this, short, lam, clocks]
  · exact (north_pole h).mono fun p => le_trans (by norm_num) p.le

theorem main_cell (h : Inlet) : ∃ c : Hy Core.Cell, Anchorage c := by
  have : Ev (∃ s : Patch, s.valid north ∧ ‖s.focus north‖ ≤ 0.11) := by
    refine .of_forall ?_
    intro i
    obtain ⟨s, x, m, e⟩ := Patch.cover north
    rw [←e]
    refine ⟨s, s.valid_pt _, ?_⟩
    rw [s.focus_pt (m.trans (by norm_num))]
    exact m.trans (by norm_num)
  obtain ⟨_, chart⟩ := ev_exists.mp this
  exact ⟨_, anchor h (.of_forall le_rfl) base_case chart⟩

theorem Anchorage.high (h : Anchorage c) (one : Ev (1 ≤ p))
    (l : ¬ Low p) (u : p ≲[faint] pitch) : Core.High c p where
  one_le := one
  low := by
    have : N ^ dFlat ≲[faint] p * R := by unfold Low at l; ugrow [l]
    unfold dFlat at this ⊢
    price [this, rp, h.le]
  high := u.trans h.gear.2

abbrev outer [UIdx] (e : Event) := max R e.tile.R

def NearPort (e : Hy Event) : Prop :=
  Ev (cdist e.center north ≤ 0.00005 * outer e)

variable {e : Hy Event}

private theorem outer_ge : Ev (R ≤ outer e ∧ e.tile.R ≤ outer e) :=
  .of_forall ⟨le_max_left .., le_max_right ..⟩

theorem distant (h : Inlet) (l : ¬ Low e.k) (f : ¬ NearPort e)
    (m : Ev (y ∈ FL.box)) :
    Ev (0.000002 * e.tile.R ≤ cdist (post y) e.center) ∧
      1 ≺[faint] e.k * cdist (post y) e.center := by
  have d : Ev (0.00001 * R ≤ cdist (post y) e.center ∧
      0.000002 * e.tile.R ≤ cdist (post y) e.center) := by
    filter_upwards [post_dist h m, ev_not.mpr f, outer_ge (e := e), rp] with i d f g p
    rw [cdist_comm]
    price [(cdist_le_dist ..).trans d, f, g, p, cdist_triangle e.center (post y) north]
  refine ⟨d.mono (fun a => a.2), ?_⟩
  unfold Low dFlat at l
  price [l, d, rp, mf]

structure Docked (e : Hy Event) : Prop extends Playing pan e where
  core : Inlet
  near : NearPort e
  one : Ev (1 ≤ e.k)
  deep : ¬ Low e.k

namespace Docked

variable (h : Docked e)
include h

private theorem shape : Ev (e.tile.Shape e.k) := by
  filter_upwards [MosaicOK.shape, h.one, h.tile] with i s o t using (s _ o _ t).1

private theorem size : Ev (0 < e.tile.R ∧ e.tile.R ≤ 1) :=
  h.shape.mono fun g => ⟨g.pos, g.hi⟩

private theorem gpos : Ev (0 < e.tile.G) :=
  h.shape.mono fun g => lt_of_lt_of_le (Real.rpow_pos_of_pos m_pos _) g.G_lo

theorem gear : e.tile.G ≐[faint] pitch := by
  let t : Hy ℝ := clock e.tile.center
  have th : arc instant t ≲ d ^ (-2 : ℝ) := by
    refine Bound.trans (.of_ev_eq ?_) h.halo
    refine .of_forall ?_
    intro
    rw [Event.center, Event.turn]
    split <;> rfl
  have d : Ev (arc instant t ≤ d ^ (-4 : ℝ)) := by price [th]
  have l := (Timing.drift instant t d).mono fun g => g.1
  have r := (Timing.drift t instant (d.mono fun g => (arc_comm ..).trans_le g)).mono fun g => g.1
  have m : e.tile.G ≐ P t := MosaicOK.gear h.one h.tile h.factor
  have g : Ev (0 < P t) := .of_forall (P_pos _)
  change Ev (freq ≤ _) at l
  change Ev (P t ≤ 2 * freq) at r
  ugrow [l, r, g, m, clocks, freq_p]

private abbrev tileBeam [UIdx] (e : Event) := width e.tile.center

private theorem tile_beam : Ev (tileBeam e ≤ 4 * e.tile.R) :=
  h.shape.mono fun g => g.width

private theorem tile_min : N ≲[faint] e.tile.R * pitch := by
  have l : Ev (N / e.tile.G ≤ e.tile.R) :=
    h.shape.mono fun g => (le_max_left ..).trans g.lo
  ugrow [l, h.gear, h.gpos, np]

private theorem delta : Ev (|tileBeam e - beam| ≤ 0.0001 * outer e) := by
  filter_upwards [h.near] with i d
  have w : width e.center = tileBeam e := by
    rw [Event.center, Event.turn]; split
    · exact mirror_width _
    · rfl
  rw [←w, ←north_width]
  price [Stripe.width_dist e.center north, d]

private theorem larger_tile (b : Ev (R ≤ e.tile.R)) :
    e.tile.R * pitch ≲[faint] N ∨ Ev (e.tile.R ≤ 10 * tileBeam e) := by
  rcases ev_or.mp (h.shape.mono fun g => g.annulus) with l|l
  · left
    have m : Ev (N ^ thicken / e.k < e.tile.R / 4) := by
      have u := h.deep
      unfold Low dFlat at u
      unfold thicken
      price [u, b, rp, h.one, mf]
    have n : Ev (e.tile.R ≤ 4 * (N / e.tile.G)) := by
      filter_upwards [l, m] with i l m
      rw [floorRadius] at l
      rcases max_choice (N / e.tile.G) (min 1 (N ^ thicken / e.k)) with c|c
      · rwa [c] at l
      rw [c] at l
      price [l, m, min_le_right (1 : ℝ) (N ^ thicken / e.k)]
    ugrow [n, h.size, h.gear, h.gpos]
  · right; exact l

private theorem larger_base : BaseCase (outer e) := by
  by_cases b : Ev (R ≤ e.tile.R)
  · have w : Ev (outer e = e.tile.R) := b.mono fun g => max_eq_right g
    rcases h.larger_tile b with u|u
    · left; ugrow [w, u]
    · right; price [w, u, h.delta, h.size]
  · have w : Ev (outer e = R) := (ev_not.mpr b).mono fun g => max_eq_left (le_of_not_ge g)
    rcases base_case with u|u
    · left; ugrow [w, u]
    · right; price [w, u]

private theorem outer_r : outer e ≲[faint] R := by
  rcases h.larger_base with b|b
  · ugrow [b, valid.floor, lam, pp]
  · price [b, beam_le, rp, outer_ge (e := e)]

private theorem comparable : outer e ≲[faint] e.tile.R := by
  rcases h.larger_base with b|b
  · ugrow [b, h.tile_min, pp]
  · price [b, h.delta, h.tile_beam, rp, outer_ge (e := e)]

private theorem short : Ev (outer e ≤ 0.01) := by
  price [h.outer_r, radius_f h.core]

omit h in
private theorem z_cdist [UIdx] (p q : ESU) : |ESU.z p - ESU.z q| ≤ cdist p q := by
  have a : |ESU.z p - ESU.z q| ≤ dist p.2 q.2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact norm_le_pi_norm (p.2.1 - q.2.1) 3
  exact a.trans (le_max_right ..)

theorem unflipped : Ev (e.flip = false) := by
  filter_upwards [h.short, h.near, h.shape, outer_ge (e := e), north_pole h.core] with i s n g t p
  by_cases b : e.flip
  · have z : ESU.z e.center = -ESU.z e.tile.center := by
      rw [Event.center, Event.turn, ite_eq_left b]
      rfl
    have a : 1 / 2 ≤ ESU.z e.tile.center := g.pole (t.2.trans s)
    exfalso
    price [z, a, p, z_cdist e.center north, n, s]
  · simpa only [Bool.not_eq_true] using b

private theorem approach :
    Ev (cdist e.tile.center north ≤ 0.00005 * outer e) := by
  filter_upwards [h.near, h.unflipped] with i n f
  rwa [Event.center, Event.turn, f, ite_eq_right Bool.false_ne_true] at n

private theorem chart : Chart e.tile.chart := by
  filter_upwards [h.shape, h.short, h.approach] with i g s n
  obtain ⟨v, u⟩ := g.chart north (by rw [cdist_comm]; price [n, s])
  exact ⟨v, u.trans (by norm_num)⟩

abbrev dock [UIdx] (e : Event) := seat e.tile.chart (outer e)

theorem inlet_cell : Anchorage (dock e) :=
  anchor h.core (.of_forall (le_max_left ..)) h.larger_base h.chart

theorem home : Core.Home (dock e) e :=
  ⟨h.one, h.unflipped, h.tile, h.approach, .of_forall rfl,
    by
      change Ev (e.tile.R ≤ 2 * outer e)
      price [outer_ge (e := e), rp],
    h.comparable⟩

theorem high (lo : Ev (e.k ≤ p)) (hi : Ev (p ≤ e.tile.G)) :
    Core.High (dock e) p := by
  apply h.inlet_cell.high
  · exact (h.one.and lo).mono fun g => g.1.trans g.2
  · intro l
    apply h.deep
    unfold Low at l ⊢
    ugrow [l, lo, h.one, rp]
  · ugrow [hi, h.gear, h.one, lo]

end Docked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP
