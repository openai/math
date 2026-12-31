module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Arm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal.Peak

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The chime Fourier solver

* Fourier solver (`Cone.solve`): Solve the rectangular transport equation if
  there's clearance in the narrow frequency cone. Here anisotropic arc control
  is critical to reach just that cone; and the clearance ensures the solution
  has the same regularity. The axis (both angular modes zero) needs no clearance:
  we absorb it into the allowed toric defect.
* Arithmetic choice of the peak, and the clearance argument it feeds.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal

set_option autoImplicit false

/-!
## Arithmetic choice of the peak

We discard resonance bands on each side of the possible stationary
point of an angular frequency. The pitch is the period average; the
twist lower bound integrated over the period suffices.
See ADS.
-/

set_option genSizeOf false
set_option genInjectivity false
noncomputable section

open Ultra Set MeasureTheory

namespace ChoirProof

abbrev Lattice := ℤ × ℤ × ℤ

def gap (k : Lattice) : ℝ :=
  (1 + |(k.1:ℝ)|) * (1 + |(k.2.1:ℝ)|) * (1 + |(k.2.2:ℝ)|)

theorem one_le_gap (k : Lattice) : 1 ≤ gap k := by
  unfold gap; exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_right (abs_nonneg _))) (le_add_of_nonneg_right (abs_nonneg _))

theorem summable_gap : Summable (fun k => 1 / gap k ^ 2) := by
  have z : Summable (fun n : ℕ => 1 / (n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  let f := fun n : ℤ => 1 / (1 + |(n:ℝ)|)^2
  have h : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [f, add_comm] using (summable_nat_add_iff 1).mpr z
  have hn : 0 ≤ f := fun _ => div_nonneg zero_le_one (sq_nonneg _)
  have H := h.mul_of_nonneg (h.mul_of_nonneg h hn hn) hn
    (fun _ => mul_nonneg (hn _) (hn _))
  simpa only [gap, f, mul_assoc, mul_pow, one_div, mul_inv] using H

theorem smallSet (S : Set ℝ) (b : ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → y - x ≤ b) :
    volume S ≤ ENNReal.ofReal b := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  intro x hx y hy
  rcases lt_trichotomy x y with h'|rfl|h'
  · rw [edist_comm, edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr h')]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy h')
  · simp
  · rw [edist_dist, Real.dist_eq, abs_of_pos (sub_pos.mpr h')]
    exact ENNReal.ofReal_le_ofReal (h y hy x hx h')

variable [Request] [Design] [Block] [Bell] [AlmanacTables] [Harbor.Legacy]

section
open Harbor
open scoped ContDiff
variable [UIdx] (h : Legacy.RealTwist)
abbrev band := Set.Icc (0.239:ℝ) 0.241

omit [Harbor.Legacy] in
theorem period_pos : 0 < period :=
  mul_pos (zero_lt_one.trans_le AlmanacTables.multiple_bounds.1)
    (div_pos (mul_pos (by norm_num) Real.pi_pos) ((pow_pos m_pos 2).trans_le Bell.slow_bounds.1))

include h

theorem spin_cont {c} (hc : c ∈ band) : Continuous (spin c) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have f : ContDiffAt ℝ ∞ (Function.uncurry (fun t c => Legacy.lens.freq (t,c))) (t,c) :=
    h.smooth c hc t
  exact ((f.fderiv (g := fun _ => c) (m := ∞) contDiffAt_const (by simp)).clm_apply
    (g := fun _ => (1:ℝ)) contDiffAt_const).continuousAt.neg

def rate (u v c t : ℝ) := u * fast c t + v * spin c t

theorem cont (u v) {c} (hc : c ∈ band) : Continuous (rate u v c) := by
  have f : Continuous (fun t => Legacy.lens.freq (t,c)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (h.smooth c hc t).continuousAt.comp (f := fun t => (t,c)) (continuousAt_id.prodMk_nhds continuousAt_const)
  exact (continuous_const.mul (f.add (continuous_const.mul (spin_cont h hc)))).add
    (continuous_const.mul (spin_cont h hc))

def twist (c t : ℝ) := deriv (deriv (fun z => Legacy.lens.freq (t,z))) c

theorem deriv_rate (u v t) {c} (hc : c ∈ band) :
    HasDerivAt (fun z => rate u v z t) (-(u*c+v) * twist c t) c := by
  have f : ContDiffAt ℝ ∞ (fun z => Legacy.lens.freq (t,z)) c :=
    (h.smooth _ hc t).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have df : ContDiffAt ℝ ∞ (deriv (fun z => Legacy.lens.freq (t,z))) c :=
    (f.fderiv_right (by simp)).clm_apply contDiffAt_const
  have s' : HasDerivAt (fun z => spin z t) (-twist c t) c :=
    (df.differentiableAt (by decide)).hasDerivAt.neg
  convert! (((f.differentiableAt (by decide)).hasDerivAt.add
    ((hasDerivAt_id' c).mul s')).const_mul u).add (s'.const_mul v) using 1
  unfold spin
  ring

omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Harbor.Legacy] [UIdx] h in
theorem combine {x y z B e u v : ℝ} (hz : z ∈ Ioo x y)
    (hx : B ≤ e*(u*x+v)) (hy : B ≤ e*(u*y+v)) :
    B ≤ e*(u*z+v) := by
  rcases le_total 0 (e*u) with hp|hp
  · linear_combination hx + mul_le_mul_of_nonneg_left hz.1.le hp
  · linear_combination hy + mul_le_mul_of_nonpos_left hz.2.le hp

theorem rate_diff {x y e u v B} (hx : x ∈ band) (hy : y ∈ band) (hxy : x < y)
    (hx' : B ≤ e*(u*x+v)) (hy' : B ≤ e*(u*y+v)) (hb : 0 ≤ B)
    (hl : m^2 ≤ photonWidth^2/1000) (t) :
    B * m^2 * (y-x) ≤ e * (rate u v x t - rate u v y t) := by
  have inb : Icc x y ⊆ band := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z,hz,d⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (fun _ hz => (deriv_rate h u v t (inb hz)).continuousAt.continuousWithinAt)
    (fun _ hz => deriv_rate h u v t (inb (Ioo_subset_Icc_self hz)))
  have htw : m^2 ≤ twist z t := hl.trans
    (h.bounds z (inb (Ioo_subset_Icc_self hz)) t).2.2.1
  have hmul := mul_le_mul (combine hz hx' hy') htw (sq_nonneg _)
    (hb.trans (combine hz hx' hy'))
  refine (mul_le_mul_of_nonneg_right hmul (sub_nonneg.mpr hxy.le)).trans ?_
  apply le_of_eq
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at d
  linear_combination -e*d

theorem pitch_diff {x y e u v B} (hx : x ∈ band) (hy : y ∈ band) (hxy : x < y)
    (hx' : B ≤ e*(u*x+v)) (hy' : B ≤ e*(u*y+v)) (hb : 0 ≤ B)
    (hl : m^2 ≤ photonWidth^2/1000) :
    B * m^2 * (y-x) ≤ e * (pitch x u v - pitch y u v) := by
  have p := period_pos
  have ix := (cont h u v hx).intervalIntegrable 0 period (μ := volume)
  have iy := (cont h u v hy).intervalIntegrable 0 period (μ := volume)
  have H := intervalIntegral.integral_mono_on p.le intervalIntegrable_const
    ((ix.sub iy).const_mul e) (fun t _ => rate_diff h hx hy hxy hx' hy' hb hl t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ix iy, mul_comm] at H
  unfold pitch
  rw [← sub_div, ← mul_div_assoc, le_div_iff₀ p]
  exact H

def bad (k : Lattice) : Set ℝ :=
  {x | x ∈ band ∧ (k.1 ≠ 0 ∨ k.2.1 ≠ 0) ∧
    |pitch x k.1 k.2.1 + (2 * Real.pi / period) * k.2.2| < (m / gap k)^4}

omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Harbor.Legacy] [UIdx] h in
theorem flat {u v : ℤ} {x y B : ℝ} (hx : |u*x + v| < B) (hy : |u*y + v| < B)
    (hu : u ≠ 0 ∨ v ≠ 0) (hb : B ≤ 1) :
    y-x ≤ 2*B := by
  have big (z : ℤ) (hz : z ≠ 0) : 1 ≤ |(z:ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  by_cases hz : u = 0
  · simp only [hz, Int.cast_zero, zero_mul, zero_add] at hx
    exact (not_lt_of_ge (hb.trans (big v (hu.resolve_left (not_not_intro hz)))) hx).elim
  calc
    _ ≤ |y-x| := le_abs_self _
    _ ≤ |u*(y-x)| := by rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) (big u hz)
    _ = |(u*y+v) - (u*x+v)| := by rw [add_sub_add_right_eq_sub, mul_sub]
    _ ≤ _ := by rw [two_mul]; exact (abs_sub _ _).trans (add_le_add hy.le hx.le)

theorem bad_small (hl : m^2 ≤ photonWidth^2/1000) (k : Lattice) :
    volume (bad k) ≤ ENNReal.ofReal (6 * m * (1 / gap k ^ 2)) := by
  have g := one_le_gap k
  have gp := zero_lt_one.trans_le g
  let B := m / gap k ^ 2
  have b : 0 < B := div_pos m_pos (pow_pos gp _)
  have b1 : B ≤ 1 := div_le_one_of_le₀
    ((show m ≤ 1 from Real.rpow_le_one d_pos.le d_lt_one.le (Nat.cast_nonneg _)).trans (one_le_pow₀ g)) (sq_nonneg _)
  let f (x : ℝ) := k.1*x + k.2.1
  let F := {x ∈ bad k | |f x| < B}
  let S (e : ℝ) := {x ∈ bad k | B ≤ e * f x}
  have cov : bad k ⊆ F ∪ (S 1 ∪ S (-1)) := by
    intro x hx
    rcases lt_or_ge |f x| B with h|h
    · exact Or.inl ⟨hx,h⟩
    right
    rcases le_abs.mp h with h|h
    · exact Or.inl ⟨hx, by simpa⟩
    · exact Or.inr ⟨hx, by simpa⟩
  have sm (e) (he : |e| = 1) : volume (S e) ≤ ENNReal.ofReal (2*B) := by
    apply smallSet
    rintro x ⟨⟨hx,_,bx⟩,ex⟩ y ⟨⟨hy,_,by'⟩,ey⟩ hxy
    apply le_of_mul_le_mul_left _ (mul_pos b (pow_pos m_pos 2))
    refine (pitch_diff h hx hy hxy ex ey b.le hl).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, he, one_mul]
    rw [← add_sub_add_right_eq_sub _ _ ((2 * Real.pi / period) * k.2.2)]
    refine ((abs_sub _ _).trans (add_le_add bx.le by'.le)).trans ?_
    apply le_of_eq
    unfold B
    rw [div_pow]
    ring
  have near : volume F ≤ ENNReal.ofReal (2*B) := smallSet _ _ fun _ hx _ hy _ =>
    flat hx.2 hy.2 hx.1.2.1 b1
  refine ((measure_mono cov).trans (measure_union_le _ _)).trans ?_
  refine (add_le_add near ((measure_union_le _ _).trans (add_le_add
    (sm 1 abs_one) (sm _ (by simp))))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold B
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem choose (hl : m^2 ≤ photonWidth^2/1000)
    (hs : 6 * m * (∑' k, 1 / gap k ^ 2) < d ^ (s 292 : ℝ))
    (hn : d ^ (s 292 : ℝ) ≤ 0.001) : Jewels := by
  let δ := d ^ (s 292 : ℝ)
  have δp : 0 < δ := Real.rpow_pos_of_pos d_pos _
  have ht : volume (⋃ k, bad k) < ENNReal.ofReal δ := by
    refine (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum (bad_small h hl)).trans_lt ?_)
    have pm := m_pos
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_gap.mul_left _),
      tsum_mul_left]
    exact (ENNReal.ofReal_lt_ofReal_iff δp).mpr hs
  obtain ⟨x,hx,kx⟩ : ∃ x ∈ Icc 0.24 (0.24+δ), x ∉ ⋃ k, bad k := by
    rw [← not_subset]
    intro sub
    apply not_le_of_gt ht
    simpa [Real.volume_Icc] using measure_mono (μ := volume) sub
  have inb : x ∈ band := ⟨le_trans (by norm_num) hx.1, hx.2.trans
    (by change δ ≤ _ at hn; linarith only [hn])⟩
  have sel : ∃ c, Selected c := by
    refine ⟨x,?_,?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact sub_le_iff_le_add'.mpr hx.2
    · intro u v w huv
      exact le_of_not_gt fun h => kx (mem_iUnion.mpr ⟨(u,v,w), inb, huv, h⟩)
  refine ⟨?_,h⟩
  unfold peak
  rw [dite_eq_left sel]
  exact sel.choose_spec

end

omit [Bell] [AlmanacTables] [Harbor.Legacy] in
theorem trust (C : ℝ) :
    Ev (m^2 ≤ photonWidth^2/1000) ∧
    Ev (6 * m * C < d ^ (s 292 : ℝ)) ∧
    Ev (d ^ (s 292 : ℝ) ≤ 0.001) := by
  constructor
  · unfold photonWidth ridgeRatio; eprice []
  constructor
  · eprice []
  · eprice []

variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy.Begin]

public theorem reservation : PeakTheory := by
  constructor
  obtain ⟨hl,hs,hn⟩ := trust (∑' k, 1 / gap k ^ 2)
  filter_upwards [Harbor.Legacy.Begin.real, hl, hs, hn] with u a b c d using choose a b c d

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Crystal.ChoirProof.reservation
end

end ChoirProof

end

/-! ## Fourier solver -/

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Zoom] [Harbor.Legacy] (a : Wave)

namespace Cone

-- For simple signatures allow the ambient instances.

set_option linter.unusedSectionVars false

section
omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Harbor.Legacy]
theorem int_abs {u : K} (h : IntK u) (hn : u ≠ 0) : 1 ≤ |u| := by
  rcases lt_or_gt_of_ne hn with h' | h'
  · rw [abs_of_neg h']
    simpa only [zero_add] using IntK.zero.add_one_le h.neg (neg_pos.mpr h')
  · rw [abs_of_pos h']
    simpa only [zero_add] using IntK.zero.add_one_le h h'
end

abbrev Cube := K × K × K

def axis (k : Cube) : Prop := k.1 = 0 ∧ k.2.1 = 0

/-- Transport divisor (without the imaginary unit). -/
def depth (x : Label K) (k : Cube) : K :=
  k.1 + k.2.1 * yaw a x + k.2.2 * (circle / a.τ) * tick a x

/-- Required clearance in the narrow frequency cone. -/
def Clearance : Prop :=
  ∀ x ∈ field a, ∀ k : Cube, IntK k.1 → IntK k.2.1 → IntK k.2.2 →
    Price (-a.j) k.2.1 → Price (-(2*a.j)) k.2.2 → ¬axis k →
    Low a.mist (depth a x k)

/-! ## Parametrized cubes -/

def shift (r : Cube) := drift (r.1*circle) (r.2.1*circle) (r.2.2*a.τ)

def spin (x : Label K) (r : Cube) := x + shift a r

theorem shift_add (r s) : shift a (r+s) = shift a r + shift a s := by
  simp [shift,drift,add_mul]

theorem spin_add (x r s) : spin a x (r+s) = spin a (spin a x s) r := by
  rw [add_comm]; unfold spin
  rw [shift_add,add_assoc]

theorem spin_c (x r) : (spin a x r).c = x.c := add_zero _
theorem spin_v (x r) : (spin a x r).v = x.v := add_zero _

theorem spin_zero (x) : spin a x 0 = x := by simp [spin,shift,drift]

variable {a}

theorem spin_mem {x} (hx : x ∈ field a) (r) : spin a x r ∈ field a :=
  (rect a).swap hx (spin_c _ _ _)

theorem lift_spin {A B : Type} [Reps A B] {s : Set A} {x} (hx : LiftsOn x s)
    {r} (hr : LiftsOn r s) :
    LiftsOn (fun z => spin a (x z) (r z)) s :=
  hx.add (.pair (.const _) (.pair (.const _)
    (.pair ((hr.fst.mul (.const _)).pair (hr.snd.fst.mul (.const _)))
      (hr.snd.snd.mul (.const _)))))

theorem spin_trial {x} (hx : a.chime.Trial x) (r) :
    a.chime.Trial (fun t => spin a (x t) r) :=
  (rect a).trial (((rect a).pass hx).add (.const _)) (fun _ ht => spin_mem (hx.maps ht) _)

theorem spin_pair {x y} (p : a.chime.Pair x y) (r) :
    a.chime.Pair (spin a x r) (spin a y r) :=
  ⟨spin_mem p.left _,spin_mem p.right _,show a.Turn _ by
    rw [spin,spin,add_sub_add_right_eq_sub]; exact p.rel⟩

theorem int_cube {k : Cube} :
    CartInt k ↔ IntK k.1 ∧ IntK k.2.1 ∧ IntK k.2.2 := by
  simp only [cartInt_prod,cartInt_k]

theorem pair_cube (k r : Cube) :
    pairZ k r = k.1*r.1 + (k.2.1*r.2.1 + k.2.2*r.2.2) := by
  simp only [pairZ_prod,pairZ_k]

theorem shift_turn (ha : 0 < a.τ) {r} (hr : CartInt r) : a.Turn (shift a r) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_⟩
  · simpa only [shift,drift,Label.θ,mul_div_cancel_right₀ _ circle_pos.ne'] using
      (int_cube.mp hr).1
  · simpa only [shift,drift,Label.ψ,mul_div_cancel_right₀ _ circle_pos.ne'] using
      (int_cube.mp hr).2.1
  · simpa only [shift,drift,Label.t,mul_div_cancel_right₀ _ ha.ne'] using
      (int_cube.mp hr).2.2

/-! ## Instructions -/

variable (a) (g : Note)

def source (x : Label K) (r : Cube) := KC.ofK (g (spin a x r))
abbrev tones (x : Label K) := fourierCoeffZ (source a g x)

/-- The multiplier we want on the relevant lattice modes.
Outside the narrow frequency cone its value does not matter. -/
noncomputable def key (x : Label K) (k : Cube) : K :=
  open Classical in if axis k then 0 else (depth a x k)⁻¹

def notes (x : Label K) (k : Cube) : KC :=
  -KC.I * KC.ofK (key a x k) * tones a g x k

def solution : Note := fun x => (synthZ (notes a g x) 0).re

structure Range (k : Cube) : Prop where
  int : CartInt k
  θ : Price (-(a.w 40)) k.1
  ψ : Price (-a.j) k.2.1
  time : Price (-(2*a.j)) k.2.2

structure Ready (g : Note) : Prop extends Temper a where
  clear : Clearance a
  source_ok : Wage a.chime g

variable {a g} [IntegrationTheory] [GenericTheory] [ArcTheory] [FourierTheory]

theorem tremor_line {u : K} {p} (hu : Price p u) : Tremor p (fun t => t * u) := by
  refine ⟨.mul .id (.const _),fun t ht => ?_⟩
  rw [zero_mul,sub_zero]
  simpa only [zero_add] using (show High 0 t from ht).mul_price hu

theorem spin_line {x} (hx : x ∈ field a) {v : Cube}
    (hθ : Price (a.w 40) (v.1 * circle))
    (hψ : Price a.j (v.2.1 * circle)) (ht : Price a.crystalTime (v.2.2 * a.τ)) (r) :
    a.chime.Trial (fun t => spin a x (r + t • v)) := by
  apply (rect a).trial _ (fun _ _ => spin_mem hx _)
  simp only [add_comm r,spin_add]
  simp only [spin,shift,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_assoc]
  exact (Pass.const _).add
    ⟨.const _,.const _,tremor_line hθ,tremor_line hψ,tremor_line ht⟩

namespace Ready
variable (h : Ready a g)
include h

/-! ### Source regularity and support -/

theorem lifts {x} (hx : x ∈ field a) : Lifts (source a g x) :=
  (h.source_ok.lifts.comp (lift_spin (.const _) .id) (fun _ _ => spin_mem hx _)).ofK

theorem per {x} (hx : x ∈ field a) : PeriodicZ (source a g x) := by
  intro r z hz
  rw [source,source,add_comm,spin_add]
  exact congrArg _ (h.source_ok.eq
    (turn_pair (spin_mem hx r) (shift_turn h.τpos hz))).symm

theorem tones_lift :
    LiftsOn (Function.uncurry (tones a g)) (field a ×ˢ gridZ.set) :=
  liftsOn_fourierCoeffZ
    (h.source_ok.lifts.comp (lift_spin LiftsOn.id.fst.fst LiftsOn.id.snd)
      (fun _ hp => spin_mem hp.1.1 _)).ofK LiftsOn.id.snd

theorem tones_arc {x} (hx : a.chime.Trial x) {k} (hk : CartInt k) :
    Arc (fun t => tones a g (x t) k) :=
  (arc_iff_fourierCoeffZ (fun _ ht => h.lifts (hx.maps ht)) (fun _ ht => h.per (hx.maps ht))).mp
    (fun r => (h.source_ok.arc (spin_trial hx r)).ofK) k hk

theorem tones_price {p c} (hp : Slice a.chime p g c) {x} (hx : x ∈ field a) (hc : x.c = c) (k) :
    Price p (tones a g x k) :=
  price_fourierCoeffZ ((h.lifts hx).mono (subset_univ _))
    (fun _ _ => (hp _ (spin_mem hx _) ((spin_c ..).trans hc)).ofK) k

theorem range {x} (hx : x ∈ field a) {k} (hk : CartInt k) (hn : tones a g x k ≠ 0) :
    Range a k := by
  have main (v : Cube) (hθ : Price (a.w 40) (v.1 * circle))
      (hψ : Price a.j (v.2.1 * circle)) (ht : Price a.crystalTime (v.2.2 * a.τ)) :
      Price 0 (k.1*v.1 + (k.2.1*v.2.1 + k.2.2*v.2.2)) := by
    rw [← pair_cube]
    exact (arc_line_iff_fourierCoeffZ (h.lifts hx) (h.per hx)).mp
      (fun r => (h.source_ok.arc (spin_line hx hθ hψ ht r)).ofK) k hk hn
  have use {u : K} {w} (hu : Price 0 (u * mon w)) : Price (-w) u := by zprice [hu]
  obtain ⟨l,_,hj,hp⟩ := h.period
  refine ⟨hk,use ?_,use ?_,use ?_⟩
  · simpa using main (mon (a.w 40),0,0) (by dsimp; zprice []) (by simp) (by simp)
  · simpa using main (0,mon a.j,0) (by simp) (by dsimp; zprice []) (by simp)
  · have v : Price a.crystalTime (mon (2*a.j) * a.τ) :=
      ((Price.mon _).mul hp.price).mono (by unfold Wave.crystalTime; linarith only [hj])
    simpa using main (0,0,mon (2*a.j)) (by simp) (by simp) v

theorem coarse {k} (hk : Range a k) : Price (-(a.w 40)) k :=
  hk.θ.pair (((hk.ψ.mono (by linarith only [h.cheap,h.met])).pair
    (hk.time.mono (by linarith only [h.j,h.cheap,h.spare,h.gap]))))

theorem tones_support {x} (hx : x ∈ field a) : GridSupportZ (tones a g x) :=
  ⟨_,fun _ hk hn => h.coarse (h.range hx hk hn)⟩

theorem low {x} (hx : x ∈ field a) {k} (hk : Range a k) (ha : ¬ axis k) :
    Low a.mist (depth a x k) :=
  let ⟨i,j,l⟩ := int_cube.mp hk.int
  h.clear x hx k i j l hk.ψ hk.time ha

/-! ### Lifting the multiplier

For lifting, truncate the inverse around zero. On the relevant modes
we are clear of this cutoff.
-/

def cut (k : Cube) := min 1 (|k.1| + |k.2.1|)
def safe (μ z : K) := z * (max (z*z) (μ*μ))⁻¹
def mark (a : Wave) := mon (a.mist+1)

omit h in
theorem cut_off {k} (hi : CartInt k) (ha : ¬ axis k) : cut k = 1 := by
  obtain ⟨i,j,_⟩ := int_cube.mp hi
  refine min_eq_left ?_
  by_cases hz : k.1 = 0
  · exact le_add_of_nonneg_of_le (abs_nonneg _) (int_abs j fun e => ha ⟨hz,e⟩)
  · exact le_add_of_le_of_nonneg (int_abs i hz) (abs_nonneg _)

omit h in
theorem safe_inv {z : K} (hz : Low a.mist z) :
    safe (mark a) z = z⁻¹ := by
  have v : mark a ≤ |z| := (hz.mon_lt_abs (lt_add_one _)).le
  have e : mark a * mark a ≤ z*z :=
    (mul_self_le_mul_self (mon_pos _).le v).trans_eq (abs_mul_abs_self _)
  rw [safe,max_eq_left e,mul_inv,← mul_assoc,mul_inv_cancel₀ hz.ne_zero,one_mul]

theorem blend {x} (hx : x ∈ field a) {k} (hk : Range a k) :
    cut k * safe (mark a) (depth a x k) = key a x k := by
  rw [key]
  split
  next p => simp [cut,p.1,p.2]
  next p => rw [cut_off hk.int p,one_mul,safe_inv (h.low hx hk p)]

omit h in
theorem safe_lift {A B : Type} [Reps A B] {s : Set A} {f : A → K} (hf : LiftsOn f s) :
    LiftsOn (fun x => safe (mark a) (f x)) s :=
  hf.mul (((hf.mul hf).max (.const _)).inv
    (fun _ _ => ((mul_pos (mon_pos _) (mon_pos _)).trans_le (le_max_right ..)).ne'))

theorem joint : LiftsOn (Function.uncurry (notes a g)) (field a ×ˢ gridZ.set) := by
  let S := field a ×ˢ (gridZ.set : Set Cube)
  have y := h.yawWage.lifts.comp (U := S) LiftsOn.id.fst (fun _ hx => hx.1)
  have t := h.tickWage.lifts.comp (U := S) LiftsOn.id.fst (fun _ hx => hx.1)
  have k : LiftsOn Prod.snd S := LiftsOn.id.snd
  have d : LiftsOn (fun z => depth a z.1 z.2) S :=
    (k.fst.add (k.snd.fst.mul y)).add ((k.snd.snd.mul (.const _)).mul t)
  have c : LiftsOn (fun z => cut z.2) S :=
    .min (.const _) (k.fst.abs.add k.snd.fst.abs)
  refine (((LiftsOn.const (-KC.I)).mul
    (c.mul (safe_lift (a := a) d)).ofK).mul h.tones_lift).congr ?_
  rintro ⟨x,k⟩ ⟨hx,hk⟩
  simp only [Function.uncurry,notes]
  by_cases hn : tones a g x k = 0
  · rw [hn,mul_zero,mul_zero]
  · rw [h.blend hx (h.range hx hk hn)]

theorem lift_notes {x} (hx : x ∈ field a) : LiftsOn (notes a g x) gridZ.set :=
  h.joint.comp (.pair (.const _) .id) (fun _ hk => ⟨hx,hk⟩)

theorem support {x} (hx : x ∈ field a) {k} (hk : CartInt k) (hn : notes a g x k ≠ 0) :
    Price (-(a.w 40)) k :=
  h.coarse (h.range hx hk (fun e => hn (by rw [notes,e,mul_zero])))

theorem grid {x} (hx : x ∈ field a) : GridSupportZ (notes a g x) :=
  ⟨_,fun _ => h.support hx⟩

/-! ### Probes -/

theorem tremor {x} (hx : a.chime.Trial x) {k} (hk : Range a k) :
    Tremor a.mist (fun t => depth a (x t) k) := by
  obtain ⟨l,hl,_,hp⟩ := h.period
  have p : Price 0 (circle / a.τ) :=
    (circle_price.price.div hp.low).mono (by linarith only [hl,h.q])
  have y := (h.yawTremor hx).mul hk.ψ
  have t := (h.tickTremor hx).mul (hk.time.mul p)
  unfold depth
  simp only [mul_comm k.2.1,mul_comm (k.2.2 * (circle / a.τ))]
  exact .add (.add (.const _) (y.mono (by linarith only [h.j,h.cheap,h.spare])))
    (t.mono (by linarith only [h.j,h.cheap,h.spare]))

theorem key_arc {x} (hx : a.chime.Trial x) {k} (hk : Range a k) :
    Arc (fun t => key a (x t) k) := by
  by_cases ha : axis k
  · simp only [key,ite_eq_left ha]
    exact .const _
  simp only [key,ite_eq_right ha]
  exact (h.tremor hx hk).arc.inv_of_price_sub
    (fun _ ht => ((h.tremor hx hk).high _ ht).price) (h.low (hx.maps zero_mem_delta) hk ha)

theorem notes_arc {x} (hx : a.chime.Trial x) (k) (hk : CartInt k) :
    Arc (fun t => notes a g (x t) k) := by
  by_cases hr : Range a k
  · exact .mul (.mul (.const _) (h.key_arc hx hr).ofK) (h.tones_arc hx hk)
  refine (Arc.const 0).congr (fun t ht => ?_)
  have hz : tones a g (x t) k = 0 := by
    by_contra hn
    exact hr (h.range (hx.maps ht) hk hn)
  rw [notes,hz,mul_zero]

theorem notes_pair {x y} (p : a.chime.Pair x y) : notes a g x = notes a g y := by
  have e : source a g x = source a g y :=
    funext fun r => congrArg _ (h.source_ok.eq (spin_pair p r))
  funext k
  unfold notes tones key depth
  rw [e,(h.wage h.yawWage).eq p,(h.wage h.tickWage).eq p]

theorem wage_solution : Wage a.chime (solution a g) where
  lifts :=
    (liftsOn_synthZ h.joint ⟨_,fun _ hx _ => h.support hx⟩ (.const 0)).re
  arc hx :=
    ((arc_synthZ_iff (fun _ ht => h.lift_notes (hx.maps ht))
      (fun _ ht => h.grid (hx.maps ht))).mpr (h.notes_arc hx) 0).re
  eq p := by rw [solution,solution,h.notes_pair p]

theorem key_price {x} (hx : x ∈ field a) {k} (hk : Range a k) :
    Price (-a.mist) (key a x k) := by
  rw [key]
  split
  · exact .zero
  next p => exact (h.low hx hk p).inv

theorem cost {p c} (hp : Slice a.chime p g c) :
    Slice a.chime (p-4*a.w 40) (solution a g) c := by
  intro x hx hc
  have hn (k) (hk : CartInt k) : Price (-a.mist + p) (notes a g x k) := by
    rw [notes]
    by_cases hz : tones a g x k = 0
    · rw [hz,mul_zero]
      exact .zero
    simpa only [zero_add] using
      (Price.I.neg.mul (h.key_price hx (h.range hx hk hz)).ofK).mul
        (h.tones_price hp hx hc k)
  refine (price_synthZ (h.lift_notes hx) (fun _ => h.support hx) hn 0).re.mono ?_
  have card : Nat.card (Cart.Index Cube) = 3 := by
    change Nat.card (Unit ⊕ Unit ⊕ Unit) = 3
    simp
  rw [card,min_eq_left (neg_nonpos.mpr ((h.j.trans h.cheap).trans h.met))]
  push_cast
  linarith only [h.met]

/-! ### Transport and the defect -/

omit h in
theorem U_spin (x r) : U a (spin a x r) = U a x :=
  U_cv (spin_c ..) (spin_v ..)

omit h in
theorem key_spin (x r k) : key a (spin a x r) k = key a x k := by
  have y : yaw a (spin a x r) = yaw a x := congrArg Label.ψ (U_spin ..)
  have t : tick a (spin a x r) = tick a x := congrArg Label.t (U_spin ..)
  unfold key depth
  rw [y,t]

theorem tones_spin {x} (hx : x ∈ field a) (r) (k) (hk : CartInt k) :
    tones a g (spin a x r) k = waveZ k r • tones a g x k := by
  have e : source a g (spin a x r) = fun z => source a g x (z+r) :=
    funext fun z => by rw [source,source,spin_add]
  rw [tones,e]
  exact fourierCoeffZ_translate (h.lifts hx) (h.per hx) r hk

theorem notes_spin {x} (hx : x ∈ field a) (r) (k) (hk : CartInt k) :
    notes a g (spin a x r) k = waveZ k r • notes a g x k := by
  rw [notes,notes,key_spin,h.tones_spin hx _ _ hk]
  exact mul_left_comm ..

theorem solve_spin {x} (hx : x ∈ field a) (r) :
    solution a g (spin a x r) = (synthZ (notes a g x) r).re := by
  rw [solution,synthZ_congr (h.notes_spin hx r),synthZ_modulate,zero_add]

def vector (a : Wave) (x : Label K) : Cube :=
  (circle⁻¹, yaw a x / circle, tick a x / a.τ)

theorem walk (x r) (t : K) :
    spin a x (r + t • vector a x) = spin a x r + t • U a x := by
  rw [add_comm,spin_add,spin]
  simp [shift,vector,U,drift,mul_assoc,circle_pos.ne',K.pi_pos.ne',h.τpos.ne']

omit h in
theorem alignment (x k) : circle * pairZ k (vector a x) = depth a x k := by
  rw [pair_cube]
  dsimp [vector,depth]
  have := circle_pos.ne'
  -- cancel circle just in the first two terms
  rw [mul_add,mul_add,mul_left_comm _ k.1,mul_inv_cancel₀ this,mul_one,
    mul_left_comm circle k.2.1,mul_div_cancel₀ _ this]
  ring

def slope (a : Wave) (g : Note) (x : Label K) (k : Cube) : KC :=
  KC.I * KC.ofK (depth a x k) * notes a g x k

omit h in
theorem real_dif {f : Cube → KC} {x v d} (hf : HasDifZ f x v d) :
    HasDifZ (fun r => (f r).re) x v d.re := by
  intro p
  obtain ⟨r,hr⟩ := hf p
  exact ⟨r,fun t ht hn => by simpa using (hr t ht hn).re⟩

theorem solution_dif {x} (hx : x ∈ field a) (r) :
    difZ (solution a g) (spin a x r) (U a (spin a x r)) = (synthZ (slope a g x) r).re := by
  rw [U_spin]
  have hd : HasDifZ (synthZ (notes a g x)) r (vector a x) (synthZ (slope a g x) r) := by
    unfold slope
    simp only [← alignment]
    exact hasDifZ_synthZ (h.lift_notes hx) (h.grid hx) r _
  exact ((real_dif hd).congr_line (Filter.Eventually.of_forall
    (fun t => by rw [← h.walk,h.solve_spin hx]))).difZ

theorem divide {x} (hx : x ∈ field a) {k} (hk : CartInt k) (ha : ¬axis k) :
    slope a g x k = tones a g x k := by
  rw [slope,notes,key,ite_eq_right ha]
  by_cases hz : tones a g x k = 0
  · rw [hz,mul_zero,mul_zero]
  have hl := h.low hx (h.range hx hk hz) ha
  rw [← mul_assoc,mul_mul_mul_comm,← KC.ofK_mul,mul_inv_cancel₀ hl.ne_zero,
    mul_neg,KC.I_mul_I,neg_neg,KC.ofK_one,mul_one,one_mul]

def defect (a : Wave) (g : Note) : Note :=
  fun x => g x - difZ (solution a g) x (U a x)

def remainder (a : Wave) (g : Note) (x : Label K) (k : Cube) :=
  tones a g x k - slope a g x k

theorem defect_spin {x} (hx : x ∈ field a) (r) :
    defect a g (spin a x r) = (synthZ (remainder a g x) r).re := by
  have e : synthZ (tones a g x) = source a g x :=
    synthZ_fourierCoeffZ (h.lifts hx) (h.per hx) (h.tones_support hx)
  unfold remainder
  rw [defect,h.solution_dif hx,synthZ_sub,e,KC.sub_re,source,KC.ofK_re]

theorem defect_angles {x} (hx : x ∈ field a) (r : Cube) (hr : r.2.2 = 0) :
    defect a g (spin a x r) = defect a g x := by
  have e (k) (hk : CartInt k) :
      waveZ k r • remainder a g x k = remainder a g x k := by
    by_cases ha : axis k
    · simp [waveZ,pair_cube,ha.1,ha.2,hr]
    rw [remainder,h.divide hx hk ha,sub_self,smul_zero]
  calc
    _ = defect a g (spin a x 0) := by
      rw [h.defect_spin hx,h.defect_spin hx]
      have p := synthZ_modulate (remainder a g x) r 0
      rw [synthZ_congr e,zero_add] at p
      rw [p]
    _ = _ := by rw [spin_zero]

theorem toric {x} (hx : x ∈ field a) : (defect a g).toric x := by
  intro θ ψ
  have e : x.atAng θ ψ = spin a x ((θ-x.θ)/circle, (ψ-x.ψ)/circle, 0) := by
    apply extL <;> simp [spin,shift,drift,lab,Label.atAng,circle_pos.ne']
  rw [e]
  exact h.defect_angles hx _ rfl

theorem wage_defect [TransferTheory] [FilterTheory] : Wage a.chime (defect a g) :=
  h.source_ok.sub (wage_drift h.chime h.wage_solution (.const _)
    (h.wage h.yawWage) (h.wage h.tickWage))

theorem both {p c} (hp : Slice a.chime p g c) :
    Slice a.chime (p-5*a.w 40) (solution a g) c ∧
    Slice a.chime (p-5*a.w 40) (defect a g) c := by
  have hw := (h.j.trans h.cheap).trans h.met
  refine ⟨slice_lower (h.cost hp) (by linarith only [hw]),fun x hx hc => ?_⟩
  exact ((hp x hx hc).mono (by linarith only [hw])).sub
    ((cash_drift h.wage_solution (h.cost hp) h.chime hx hc
      .one (h.yawPrice hx) (h.tickPrice hx)).mono (by linarith only))

end Ready

/-- The solver on the rectangular chime. -/
theorem solve [TransferTheory] [FilterTheory] (ha : Temper a) (hc : Clearance a) :
    Rectangular a (5*a.w 40) :=
  fun g hg =>
    have h : Ready a g := ⟨ha,hc,hg⟩
    ⟨_,_,h.wage_solution,h.wage_defect,
      fun _ hx => ⟨add_sub_cancel ..,h.toric hx⟩,fun _ _ => h.both⟩

end Cone

/-! ## Clearance

There are two regimes: in the short one there is elementary
separation, starting with the fast frequency. In the long one we
transfer arithmetic from the real choice. At that point the cost of
the period stably fits under the next budget. We state the needed
price assumptions separately from the calendar proofs.
-/

open Ultra

variable [Harbor.Morn] [Harbor.Shed]

/-- Hypotheses for both regimes. -/
structure Firm : Prop extends Temper a where
  valid : a.Valid
  music : a.Music
  little : Price 0 a.p.s
  zone : ∀ x ∈ field a, |x.c - 0.24| ≤ 0.0001

/-- Long-price hypotheses. -/
structure Wide : Prop extends Firm a where
  choir : Choir a.p a.peak
  peak_mem : a.peak ∈ a.ridge
  jpos : 0 < a.j
  δ : ∀ x ∈ field a, Price (1000*a.j) (x.c - a.peak)
  cv : a.p.w ≤ a.j
  mass : Low a.j a.p.m
  premium : 100*a.j ≤ a.mist
  read_m : Reads a.p.m (a.p.atWorld m)
  read_τ : Reads a.τ (a.p.atWorld Harbor.period)
  no_shift : ∀ v, a.shift v = 0

namespace Firm
variable {a} (h : Firm a)
include h

theorem zone' {x} (hx : x ∈ field a) : x.c ∈ Icc 0.239 0.241 := by
  constructor <;> linarith only [abs_le.mp (h.zone x hx)]

end Firm

abbrev spot (a : Wave) (v : K) : Label K := (a.peak,v,(0,0),0)

namespace Wide

-- Now allow all ambient calculus instances.

set_option linter.unusedSectionVars false
variable {a} (h : Wide a)
include h

theorem spot_mem (v) : spot a v ∈ field a := h.peak_mem

theorem core {c} (hc : c ∈ disc a.j a.peak) :
    c ∈ Icc 0.239 0.241 ∧ c ∈ Icc 0.092 0.25 := by
  have d : |c-a.peak| ≤ 0.0001 := by
    rw [← abs_of_pos (show (0:K) < 0.0001 by norm_num)]
    exact (((mem_disc.mp hc).mono h.jpos.le).abs_lt (by zprice [])).le
  have v : |a.peak - 0.24| ≤ 0.0001 := h.zone _ (h.spot_mem 0)
  constructor <;> constructor <;> linarith only [abs_le.mp d,abs_le.mp v]

/-! ### Real transfer -/

theorem freq_near (t) : NearZ (t,a.peak) a.p.freqDom := by
  refine ⟨a.j,fun z hz => ?_⟩
  have r := (h.core (mem_disc.mpr (mem_disc.mp hz).snd)).1
  exact ⟨(by norm_num : (0.08:K) ≤ 0.239).trans r.1,
    r.2.trans (le_add_of_le_of_nonneg (by norm_num) (by positivity))⟩

theorem band_raw : Ev (a.p.atWorld peak ∈ Icc (0.239:ℝ) 0.241) := by
  have v : |a.peak - 0.24| ≤ 0.0001 := h.zone _ (h.spot_mem 0)
  have l := (Reads.real 0.239).ev_lt h.choir.read
  have r := h.choir.read.ev_lt (Reads.real 0.241)
  have el : K.real 0.239 = 0.239 := by norm_num [map_ofNat]
  have er : K.real 0.241 = 0.241 := by norm_num [map_ofNat]
  rw [el] at l
  rw [er] at r
  exact ((l (by linarith only [abs_le.mp v])).and (r (by linarith only [abs_le.mp v]))).mono
    fun p => ⟨p.1.le,p.2.le⟩

variable [TransferTheory] [RenderIntegrationTheory]

theorem freq_read {t} {T : Hy ℝ} (ht : Reads t T) :
    Reads (a.p.lens.freq (t,a.peak))
      (a.p.atWorld (fun t => Harbor.Legacy.lens.freq (t,peak)) T) :=
  h.valid.optic.freq_model (h.freq_near t).mem (ht.pair h.choir.read)

omit h in
private theorem partial_deriv {f : ℝ × ℝ → ℝ} {t c} (hf : DifferentiableAt ℝ f (t,c)) :
    fderiv ℝ f (t,c) (0,1) = deriv (fun z => f (t,z)) c :=
  (hf.hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv.symm

theorem speed_read {t} {T : Hy ℝ} (ht : Reads t T) :
    Reads (a.p.lens.speed (t,a.peak)) (a.p.atWorld (spin peak) T) :=
  (h.valid.optic.freq_model.reads_difZ h.valid.optic.freq_tame
    (h.freq_near t) (ht.pair h.choir.read) (.pair .zero .one)).neg.congr
    ((h.valid.optic.freq_tame.differentiable (h.freq_near t).mem
      (ht.pair h.choir.read)).mono fun e => congrArg Neg.neg (partial_deriv e))

theorem row_read (v) {t} {T : Hy ℝ} (ht : Reads t T) :
    Reads (row a.tune.ω (spot a v) t) (a.p.atWorld (fast peak) T) ∧
    Reads (row a.tune.Ω (spot a v) t) (a.p.atWorld (spin peak) T) := by
  let x := pin (spot a v) t
  have e : a.clock x = t := by rw [Wave.clock,h.no_shift,add_zero]
  have r := h.music.omega x (h.core mem_disc_self).2
  rw [e] at r
  have s : Reads (a.tune.Ω x) (a.p.atWorld (spin peak) T) := by
    rw [r]
    exact h.speed_read ht
  refine ⟨?_,s⟩
  have f : row a.tune.ω (spot a v) t =
      a.p.lens.freq (t,a.peak) + a.peak * a.tune.Ω x := by
    rw [row,Note.ω,Note.Ω,mul_neg,Wave.tune,Wave.note,e,sub_eq_add_neg]
  rw [f]
  exact (h.freq_read ht).add (h.choir.read.mul s)

open MeasureTheory in
private theorem integrable (U V : Hy ℝ) :
    Ev (IntervalIntegrable (a.p.atWorld (fun u v => ChoirProof.rate u v peak) U V)
      volume 0 (a.p.atWorld Harbor.period)) := by
  filter_upwards [h.choir.jewels,h.band_raw] with i g b
  let := a.p.world
  exact (ChoirProof.cont g.twist _ _ b).intervalIntegrable _ _

theorem pitch_read (v) {b c} {U V : Hy ℝ} (hb : Reads b U) (hc : Reads c V) :
    Reads (b * F a (spot a v) + c * G a (spot a v)) (a.p.atWorld (pitch peak) U V) := by
  let f := row a.tune.ω (spot a v)
  let g := row a.tune.Ω (spot a v)
  have e : b * avg a.τ f + c * avg a.τ g =
      cup 0 a.τ (fun t => b • f t + c • g t) / a.τ := by
    unfold avg cup
    rw [integralZ_add,integralZ_smul,integralZ_smul,smul_eq_mul,smul_eq_mul]
    ring
  refine e.symm ▸ ?_
  exact (reads_boxZ_k .zero h.read_τ
    (fun _ _ _ ht => (hb.mul (h.row_read v ht).1).add (hc.mul (h.row_read v ht).2))
    (h.integrable U V)).div h.read_τ h.τpos.ne'

omit h in
theorem live {i} {I : Hy ℤ} (hr : Reads (i : K) (↑I)) (hn : i ≠ 0) :
    Ev (I ≠ 0) :=
  (hr.abs.ev_pos (abs_pos.mpr hn)).mono fun p e => by simp [e] at p

end Wide

open Crystal.Cone (Cube axis int_cube int_abs Clearance depth)

def gap (k : Cube) :=
  (1+|k.1|)*(1+|k.2.1|)*(1+|k.2.2|)

def strike (x : Label K) (k : Cube) :=
  k.1 * F a x + k.2.1 * G a x + circle / a.τ * k.2.2

namespace Wide
variable {a} (h : Wide a)
include h

theorem bound [TransferTheory] [RenderIntegrationTheory] (v) {k} (hk : CartInt k)
    (ha : ¬axis k) :
    (a.p.m / gap k)^4 ≤ |strike a (spot a v) k| := by
  obtain ⟨⟨u,i⟩,⟨w,j⟩,⟨z,l⟩⟩ := int_cube.mp hk
  have p : Ev (u ≠ 0 ∨ w ≠ 0) := by
    by_cases hx : k.1 = 0
    · exact (live j fun hy => ha ⟨hx,hy⟩).mono Or.inr
    · exact (live i hx).mono Or.inl
  have hg := ((Reads.one.add i.abs).mul (Reads.one.add j.abs)).mul (Reads.one.add l.abs)
  have hd := (((Reads.ofNat 2).mul .pi_const).div h.read_τ h.τpos.ne').mul l
  apply ((h.read_m.div hg (by positivity)).pow 4).le ((h.pitch_read v i j).add hd).abs
  filter_upwards [h.choir.jewels,p] with r g e
  let := a.p.world
  exact g.selected.avoids _ _ _ e

/-! ### Carry to the ridge -/

abbrev focus (v t c : K) : Label K := (c,v,(0,0),t)

theorem row_hol (v t) :
    Hol (fun c => (a.tune.ω (focus v t c), a.tune.Ω (focus v t c))) (disc a.j a.peak) := by
  intro z hz hm
  obtain ⟨_,p,q⟩ := h.music.prism (x := fun s => focus v t (z s))
    (hz.pair (.const _)) (h.core (hm zero_mem_delta)).2
    (fun _ hs => (mem_disc.mp ((disc_eq (hm zero_mem_delta)).symm ▸ hm hs :
      z _ ∈ disc a.j (z 0))).mono h.cv)
    (fun _ _ => by show High _ (v-v); rw [sub_self]; exact .zero)
    (fun _ _ => by show High _ (t-t); rw [sub_self]; exact .zero)
  exact p.pair q

theorem row_price (v t c) (hc : c ∈ disc a.j a.peak) :
    Price 0 (a.tune.ω (focus v t c), a.tune.Ω (focus v t c)) := by
  have hz := h.core hc
  have r := h.music.band.tempo (focus v t c) hz.2
  have s := (h.music.twist (focus v t c) hz.1).1
  exact .pair (Temper.stamp_tempo r).price (by zprice +sign [s.1,s.2,h.little])

variable [ArcTheory]

theorem row_move {x} (hx : x ∈ field a) (t) :
    Price (999*a.j) (row a.tune.ω x t - row a.tune.ω (spot a x.v) t,
      row a.tune.Ω x t - row a.tune.Ω (spot a x.v) t) :=
  ((h.row_hol x.v t).price_sub_disc (h.row_price x.v t)
    (mem_disc.mpr ((h.δ _ hx).high (by linarith only [h.jpos])))
    mem_disc_self (h.δ _ hx)).mono (by linarith only)

variable [IntegrationTheory] [GenericTheory]

theorem move {x} (hx : x ∈ field a) :
    Price (999*a.j) (F a x - F a (spot a x.v)) ∧
    Price (999*a.j) (G a x - G a (spot a x.v)) := by
  obtain ⟨_,_,_,p⟩ := h.period
  have hx' := h.spot_mem x.v
  unfold F G mean
  rw [← avg.sub,← avg.sub]
  exact ⟨avg.price ((h.ω.line hx).sub (h.ω.line hx')) p (fun t => (h.row_move hx t).fst),
    avg.price ((h.Ω.line hx).sub (h.Ω.line hx')) p (fun t => (h.row_move hx t).snd)⟩

variable [TransferTheory] [RenderIntegrationTheory]

theorem clear : Clearance a := by
  intro x hx k i j l p r ha hn
  have priceτ : Price 0 (circle / a.τ) := by
    obtain ⟨_,hl,_,hp⟩ := h.period
    exact (circle_price.price.div hp.low).mono (by linarith only [hl,h.q])
  have f : Price (-(2*a.j)) k.1 := by
    unfold depth at hn
    zprice [hn,h.premium,h.jpos,h.yawPrice hx,h.tickPrice hx,p,r,priceτ]
  have pg : Price (-(5*a.j)) (gap k) := by
    unfold gap
    zprice [h.jpos,f,p,r]
  have low : Low (24*a.j) (strike a (spot a x.v) k) := by
    have hp := (h.mass.div pg (by unfold gap; positivity)).pow 4
    have hb := h.bound x.v (int_cube.mpr ⟨i,j,l⟩) ha
    exact (hp.of_abs_le ((abs_of_nonneg (by positivity)).le.trans hb)).mono
      (by push_cast; linarith only)
  have e : strike a (spot a x.v) k =
      depth a x k * F a x -
      (k.1 * (F a x - F a (spot a x.v)) + k.2.1 * (G a x - G a (spot a x.v))) := by
    unfold strike depth yaw tick
    have τ := h.τpos.ne'
    have hf := (h.bar_pos hx).ne'
    field_simp
    ring
  apply low
  rw [e]
  exact ((hn.mul_price (h.pF hx).price).mono (by linarith only [h.jpos,h.premium])).sub
    (((f.mul (h.move hx).1).high (by linarith only [h.jpos])).add
      ((p.mul (h.move hx).2).high (by linarith only [h.jpos])))

end Wide

/-- Short-period clearance. -/
theorem clear_short [ArcTheory] [IntegrationTheory] [GenericTheory]
    (h : Firm a) {σ} (hs : ExactPrice σ a.p.s)
    (hσ : a.j < σ) (hm : σ ≤ a.mist) (hq : σ + 2*a.j < a.baseCost) :
    Clearance a := by
  intro x hx k i j _ p r ha
  have rg : G a x ∈ Icc (a.p.s / 1000) a.p.s :=
    avg.mem (h.Ω.line hx) h.τpos (fun t => (h.music.twist (pin x t) (h.zone' hx)).1)
  have pg : ExactPrice σ (G a x) := by zprice +sign [hs,rg.1,rg.2]
  have py : ExactPrice σ (yaw a x) := by
    unfold yaw tick
    zprice [pg,h.pF hx]
  have pt : High σ (k.2.2 * (circle / a.τ) * tick a x) := by
    obtain ⟨_,hl,_,hp⟩ := h.period
    exact ((r.mul (circle_price.price.div hp.low)).mul (h.tickPrice hx)).high
      (by linarith only [hl,hq])
  unfold depth
  refine (Low.add ?_ pt).mono hm
  have nz {u : K} (hi : IntK u) (hn : u ≠ 0) : Low 0 u := by
    zprice +sign [int_abs hi hn]
  by_cases hz : k.1 = 0
  · rw [hz,zero_add]
    simpa using (nz j (fun e => ha ⟨hz,e⟩)).mul py.low
  exact ((nz i hz).add ((p.mul py.price).high (by linarith only [hσ]))).mono
    (h.j.trans hσ.le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Crystal
