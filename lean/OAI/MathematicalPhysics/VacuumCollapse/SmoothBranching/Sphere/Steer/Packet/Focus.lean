module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet.Channel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Estimates for synthesizing the E wave packet

Concrete bounds for applying `Medium.Bounds.focus` (SB Ab1.3).
Near 0 we integrate by parts using the explicit primitive in the
$t$ variable. At the far end we integrate an upper bound.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet

set_option autoImplicit false
noncomputable section
open scoped DecArith RealArith Ultra.Grow

section
namespace Medium
open scoped FilterAll

open Set Filter Real
open scoped Topology
open scoped FastInstances

variable {m : Medium}

structure Double (m : Medium) (j : ℝ → ℝ) : Prop where
  range : ∀ x ∈ Icc 0 m.b, m.t x ∈ Icc (x/2) (2*x)
  slope : ∀ x ∈ Icc 0 m.b, j x ∈ Icc (1/2) 2
  dt : ∀ x ∈ Icc 0 m.b, HasDerivWithinAt m.t (j x)⁻¹ (Icc 0 m.b) x
  dj : ∀ x ∈ Icc 0 m.b, ∃ d, HasDerivWithinAt j d (Icc 0 m.b) x ∧ |d| ≤ 1e6

structure Tail (m : Medium) (C : ℝ) : Prop where
  large : 1 ≤ C
  low : ∀ x ∈ Icc m.b m.L, m.L-x ≤ C*m.t x
  high : ∀ x ∈ Ico m.b m.L, (5/2)/(m.t x)^2 ≤ (m.p-1e22)/(m.L-x) + C

structure Host (m : Medium) : Prop extends m.Regular where
  short : m.b ≤ 1
  double : ∃ j, m.Double j
  tail : ∃ C, m.Tail C

section Compare

lemma compare {a b σ : ℝ} {f : ℝ → ℂ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ∃ v, HasDerivWithinAt g v (Icc a b) x ∧ σ*(f x).re ≤ v) :
    σ*(∫ x in a..b, f x).re ≤ g b - g a := by
  choose! v hd hv using h
  have hi := Complex.reCLM.intervalIntegral_comp_comm (a := a) (b := b)
    (μ := MeasureTheory.volume)
    (hf.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab)
      (right_mem_Icc.mpr hab))).intervalIntegrable
  change (∫ x in a..b, (f x).re) = (∫ x in a..b, f x).re at hi
  rw [← hi, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := v) hab
    (fun x hx => (hd x hx).continuousWithinAt) ?_
    ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hf)).integrableOn_Icc)
    (fun x hx => hv x (Ioo_subset_Icc_self hx))
  intro x hx
  exact ((hd x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt

lemma through {a b : ℝ} {f : ℝ → ℂ} {g e : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ∃ v d,
      HasDerivWithinAt g v (Icc a b) x ∧ HasDerivWithinAt e d (Icc a b) x ∧
      |v-(f x).re| ≤ d) :
    |(∫ x in b..a, f x).re - (g a-g b)| ≤ e b-e a := by
  rw [intervalIntegral.integral_symm, Complex.neg_re]
  apply abs_le.mpr
  constructor
  · have hp := compare (g := fun x => g x + e x) (σ := 1) hab hf (by
      intro x hx
      obtain ⟨v, d, dv, dd, he⟩ := h x hx
      exact ⟨_, dv.add dd, by rarith [(abs_le.mp he).1]⟩)
    rarith [hp]
  · have hp := compare (g := fun x => e x - g x) (σ := -1) hab hf (by
      intro x hx
      obtain ⟨v, d, dv, dd, he⟩ := h x hx
      exact ⟨_, dd.sub dv, by rarith [(abs_le.mp he).2]⟩)
    rarith [hp]

end Compare

section Near

variable {x h : ℝ} {E : ℂ} {j : ℝ → ℝ}

def cost (k h x : ℝ) := 4e6*|k| *x + 1e8*log (x+(h^5)^2)

lemma near_integral (hm : m.Host) (hj : m.Double j) (hx : x ∈ Icc 0 m.b)
    (hs : ∀ y ∈ Icc x m.b, Safe (h^5) E (m.t y)) :
    |(m.flow m.b E x).re -
      (j x * primitive m.k E (m.t x) - j m.b * primitive m.k E (m.t m.b))| ≤
        cost m.k h m.b - cost m.k h x := by
  have hc := hm.cont_rate (Icc_subset_Icc hx.1 hm.mid.2.le) (fun y hy => (hs y hy).clean)
  apply through (g := fun y => j y * primitive m.k E (m.t y)) hx.2 hc
  intro y hy
  have s := hs y hy
  have sub := Icc_subset_Icc hx.1 (le_refl m.b)
  have z := sub hy
  obtain ⟨d, dj, hd⟩ := hj.dj y z
  have jpos : 0 < j y := lt_of_lt_of_le (by norm_num) (hj.slope y z).1
  have hp := pow_pos s.pos 2
  have h₁ := add_pos_of_nonneg_of_pos z.1 hp
  have h₂ := add_pos_of_nonneg_of_pos s.nn hp
  have dg := (dj.mul ((s.primitive_deriv m.k).comp_hasDerivWithinAt y (hj.dt y z))).mono sub
  have de := ((hasDerivAt_id' y).const_mul (4e6*|m.k|)).add
    ((((hasDerivAt_id' y).add_const ((h^5)^2)).log h₁.ne').const_mul 1e8)
  refine ⟨_, _, dg, de.hasDerivWithinAt, ?_⟩
  dsimp only [Function.comp_apply]
  rw [mul_left_comm (j y), mul_inv_cancel₀ jpos.ne', mul_one, add_sub_cancel_right, abs_mul]
  refine (mul_le_mul hd (s.primitive_abs m.k) (abs_nonneg _) (by norm_num)).trans ?_
  have hdiv : 32/(m.t y+(h^5)^2) ≤ 100*(1/(y+(h^5)^2)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ h₂ h₁]
    rarith [(hj.range y z).1, z.1, hp]
  darith [hdiv]

def overhead (m : Medium) :=
  4e6*|m.k| *m.b + 1e8 +
  2*(4*|m.k| + 32/(m.b/2))

lemma near_error (hm : m.Host) (hj : m.Double j) (hx : x ∈ Icc 0 m.b)
    (hs : ∀ y ∈ Icc x m.b, Safe (h^5) E (m.t y)) :
    |(m.flow m.b E x).re - j x * primitive m.k E (m.t x)| ≤
      m.overhead - 1e9*log h := by
  have s := hs m.b (right_mem_Icc.mpr hx.2)
  have hb := right_mem_Icc.mpr hm.mid.1.le
  have jbd : |j m.b| ≤ 2 := by
    rw [abs_of_nonneg ((show (0:ℝ) ≤ 1/2 by norm_num).trans (hj.slope _ hb).1)]
    exact (hj.slope _ hb).2
  have hp := pow_pos s.pos 2
  have hbnd : |j m.b * primitive m.k E (m.t m.b)| ≤ 2*(4*|m.k| + 32/(m.b/2)) := by
    rw [abs_mul]
    apply mul_le_mul jbd _ (abs_nonneg _) (by norm_num)
    refine (s.primitive_abs m.k).trans (add_le_add le_rfl ?_)
    exact div_le_div_of_nonneg_left (by norm_num) (half_pos hm.mid.1)
      ((hj.range _ hb).1.trans (le_add_of_nonneg_right hp.le))
  have low : 1e9*log h ≤ cost m.k h x := by
    have lo := log_le_log hp (le_add_of_nonneg_left hx.1)
    rw [log_pow, log_pow] at lo
    push_cast at lo
    unfold cost
    darith [lo, mul_nonneg (abs_nonneg m.k) hx.1]
  have high : cost m.k h m.b ≤ 4e6*|m.k| *m.b + 1e8 := by
    unfold cost
    darith [log_le_sub_one_of_pos (add_pos hm.mid.1 hp), hm.short,
      pow_le_one₀ s.pos.le s.le (n := 2)]
  have eq (a b c : ℝ) : a-b = (a-(b-c))-c := by rarith
  rw [eq _ _ (j m.b * primitive m.k E (m.t m.b))]
  refine (abs_sub _ _).trans ((add_le_add (near_integral hm hj hx hs) hbnd).trans ?_)
  unfold overhead
  rarith [low, high]

def toll (t h : ℝ) (E : ℂ) := (t+E.re)/(16*(t+(h^5)^2)^2)/2

lemma toll_nn {t} (hs : Safe (h^5) E t) : 0 ≤ toll t h E :=
  div_nonneg (div_nonneg hs.re_sum_pos.le (by positivity)) (by norm_num)

def budget (m : Medium) (h : ℝ) :=
  exp (m.overhead + 2*(4*|m.k|+32)) * h ^ (-1e9:ℝ)

lemma budget_ge (m : Medium) (hh : 0 < h) :
    exp (m.overhead-1e9*log h + 2*(4*|m.k|+32)) ≤ m.budget h := by
  rw [budget, rpow_def_of_pos hh, ← exp_add]
  exact le_of_eq (congrArg exp (by rarith))

lemma Host.near (hm : m.Host) (hh : 0 < h) (hx : x ∈ Icc 0 m.b)
    (hs : ∀ y ∈ Icc x m.b, Safe (h^5) E (m.t y)) :
    exp (m.flow m.b E x).re ≤ m.budget h * exp (-toll (m.t x) h E) := by
  obtain ⟨j, hj⟩ := hm.double
  have s := hs x (left_mem_Icc.mpr hx.2)
  have hp := s.primitive_upper m.k
  have hh' : primitive m.k E (m.t x) ≤ 4*|m.k| - 2*toll (m.t x) h E := by
    unfold toll
    rarith [hp]
  have jpos : 0 ≤ j x := le_trans (by norm_num) (hj.slope _ hx).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (m.budget_ge hh) (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  rarith [(abs_le.mp (near_error hm hj hx hs)).2, mul_le_mul_of_nonneg_left hh' jpos,
    mul_le_mul_of_nonneg_right (hj.slope _ hx).1 (toll_nn s),
    mul_le_mul_of_nonneg_right (hj.slope _ hx).2 (abs_nonneg m.k)]

lemma Host.back (hm : m.Host) (hh : 0 < h) (he : E.re = (h^5)^4)
    (hs : ∀ y ∈ Icc 0 m.b, Safe (h^5) E (m.t y)) :
    ‖Complex.exp (m.flow 0 E m.b)‖ ≤ m.budget h := by
  obtain ⟨j, hj⟩ := hm.double
  have hx := left_mem_Icc.mpr hm.mid.1.le
  have hp := primitive_lower_zero (hs 0 hx).toCore he m.k
  have hz : m.t 0 = 0 := by rarith [(hj.range 0 hx).1, (hj.range 0 hx).2]
  have jpos : 0 ≤ j 0 := le_trans (by norm_num) (hj.slope _ hx).1
  refine le_trans ?_ (m.budget_ge hh)
  have eq : m.flow 0 E m.b = -m.flow m.b E 0 := intervalIntegral.integral_symm ..
  rw [eq, Complex.norm_exp, Complex.neg_re, exp_le_exp]
  have err := (abs_le.mp (near_error hm hj hx hs)).1
  rw [hz] at err
  rarith [err, mul_le_mul_of_nonneg_left hp jpos, mul_le_mul_of_nonneg_right
    (hj.slope _ hx).2 (show 0 ≤ 4*|m.k|+32 by positivity)]

lemma toll_high {t} (hh : 0 < h) (ht : t ∈ Icc 0 (2*h))
    (he : 0 ≤ E.re) (hd : h^19/8 ≤ t+E.re) :
    1/(640*h) ≤ toll t h E := by
  have hp : 0 < t+(h^5)^2 := add_pos_of_nonneg_of_pos ht.1 (by positivity)
  rw [toll, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rarith [mul_le_mul_of_nonneg_left ht.2 ht.1, hh.le*he,
    mul_le_mul_of_nonneg_left hd hh.le, sq_nonneg (t-(h^5)^2)]

end Near

section Far

variable {x h C : ℝ} {E : ℂ}

lemma Tail.pos (ht : m.Tail C) : 0 < C := zero_lt_one.trans_le ht.large

lemma Tail.nonneg (ht : m.Tail C) (hx : x ∈ Icc m.b m.L) : 0 ≤ m.t x :=
  nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hx.2).trans (ht.low x hx)) ht.pos

lemma Host.range (hm : m.Host) (hx : x ∈ Icc 0 m.b) : m.t x ∈ Icc (x/2) (2*x) :=
  hm.double.choose_spec.range _ hx

lemma Host.nonneg (hm : m.Host) (hx : x ∈ Icc 0 m.L) : 0 ≤ m.t x := by
  rcases le_total x m.b with hl|hl
  · exact (div_nonneg hx.1 (by norm_num)).trans (hm.range ⟨hx.1, hl⟩).1
  · exact hm.tail.choose_spec.nonneg ⟨hl, hx.2⟩

def cap (m : Medium) (C : ℝ) :=
  exp ((m.p-1e22)*log (m.L-m.b) + C*m.L)

lemma Host.far (hm : m.Host) (ht : m.Tail C) (hx : x ∈ Icc m.b m.L)
    (hk : |m.k| *h^5 ≤ 1/100)
    (hs : ∀ y ∈ Icc m.b x, Safe (h^5) E (m.t y)) :
    m.weight x * exp (m.flow m.b E x).re ≤ m.cap C * (m.L-x)^(1e22:ℝ) := by
  rw [weight, cap]
  rcases hx.2.eq_or_lt with rfl|hx'
  · rw [sub_self, zero_rpow hm.pos.ne', zero_mul]
    positivity
  rw [rpow_def_of_pos (sub_pos.mpr hx'), rpow_def_of_pos (sub_pos.mpr hx'),
    ← exp_add, ← exp_add, exp_le_exp]
  let g y := C*y - (m.p-1e22)*log (m.L-y)
  have hc := hm.cont_rate (Icc_subset_Icc hm.mid.1.le hx.2) (fun y hy => (hs y hy).clean)
  have hflow : (m.flow m.b E x).re ≤ g x - g m.b := by
    rw [← one_mul (m.flow ..).re]
    apply compare hx.1 hc
    intro y hy
    have hz := lt_of_le_of_lt hy.2 hx'
    have d := ((hasDerivAt_id' y).const_mul C).sub
      ((((hasDerivAt_id' y).const_sub m.L).log (sub_pos.mpr hz).ne').const_mul (m.p-1e22))
    refine ⟨_, d.hasDerivWithinAt, ?_⟩
    rw [one_mul]
    have hp : 0 < m.t y :=
      pos_of_mul_pos_right ((sub_pos.mpr hz).trans_le (ht.low y ⟨hy.1, hz.le⟩)) ht.pos.le
    refine le_trans ((le_div_iff₀' (pow_pos hp 2)).mpr ((hs y hy).rate_upper m.k hk)) ?_
    rw [← mul_div_assoc, mul_neg_one, neg_div]
    rarith [ht.high y ⟨hy.1, hz⟩]
  unfold g at hflow
  rarith [hflow, mul_le_mul_of_nonneg_left hx.2 ht.pos.le, ht.pos*hm.mid.1]

end Far

section Wave

variable {x r D : ℝ} {E : ℂ}

private lemma vec_le {t} (s : Safe r E t) (i : Fin 3) : ‖vec E t i‖ ≤ 24 := by
  have hn : ‖E‖ ≤ 3 := by rarith [s.norm, pow_le_one₀ s.pos.le s.le (n := 2)]
  fin_cases i
  · change ‖(-2)*E^2‖ ≤ _
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_ofNat]
    rarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  · change ‖(-2)*E / plus E t‖ ≤ _
    rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat,
      div_le_iff₀ (norm_pos_iff.mpr s.clean.plus_ne)]
    rarith [s.norm, s.plus_lower]
  · change ‖2*E‖ ≤ _
    rw [norm_mul, Complex.norm_ofNat]
    rarith [hn]

def coeff (r : ℝ) := (6/r)*(24*24)

lemma wave_le (hx : x ≤ m.L) (s : Safe r E (m.t x))
    (hd : m.weight x * exp (m.flow m.b E x).re ≤ D) (i j) :
    ‖m.wave m.b E x i j‖ ≤ D * coeff r := by
  have hw : 0 ≤ m.weight x := rpow_nonneg (sub_nonneg.mpr hx) _
  have dp := (mul_nonneg hw (exp_pos _).le).trans hd
  rw [wave, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, norm_div, mul_assoc _ ‖vec _ _ i‖,
    mul_assoc]
  refine mul_le_mul hd (mul_le_mul ?_ (mul_le_mul (vec_le s i) (vec_le s j) (norm_nonneg _)
    (by norm_num)) (by positivity) (div_nonneg (by norm_num) s.pos.le))
    (by positivity) dp
  rw [div_le_div_iff₀ (norm_pos_iff.mpr s.clean.disc_ne) s.pos]
  rarith [mul_le_mul_of_nonneg_right s.norm s.pos.le, s.disc_lower]

end Wave

/-! ## Power bookkeeping -/

def small (h : ℝ) := h ^ (1e20:ℝ)
def large (h : ℝ) := h ^ (-1e15:ℝ)
def tiny (h : ℝ) := h ^ (1e17:ℝ)

structure Fine (m : Medium) (C h : ℝ) : Prop where
  pos : 0 < h
  lt : h < 1
  mid : m.b ∈ Icc h (m.L-h)
  safe : 100*(h^5)^2 ≤ h/2 ∧ C*(100*(h^5)^2) ≤ h
  pitch : |m.k| *h^5 ≤ 1/100
  budget : m.budget h ≤ large h
  near : m.L^m.p * m.budget h * coeff (h^5) ≤ large h
  far : m.cap C * m.L^(1e22:ℝ) * coeff (h^5) ≤ large h
  kill : m.L^m.p * (m.budget h * exp (-(1/(640*h)))) * coeff (h^5) ≤ small h
  vanish : m.cap C * h^(1e22:ℝ) * coeff (h^5) ≤ small h
  sep : (small h + small h)*large h < tiny h^2
  decay : large h * (tiny h + (small h+small h)) ≤ h^250

open Ultra

lemma Host.fine (hm : m.Host) (C) : ∀ᶠ h in 𝓝[>] 0, m.Fine C h := by
  apply eventually_iff_near.mpr
  intro h hh
  have pos : Ev (0 < h) := hh.mem_of_within
  have inf := near_zero_iff.mp hh.of_within
  have p : (0:ℝ) < 1/640 := by norm_num
  have d := isLittleO_iff_little.mp (isLittleO_exp_neg_mul_rpow_atTop p (-1e21)) h⁻¹
    (tendsto_inv_nhdsGT_zero.comp hh)
  have d' : exp (-(1/(640*h))) ≺₀ (h⁻¹)^(-1e21:ℝ) := by
    simpa only [mul_neg, neg_mul, div_eq_mul_inv, mul_inv_rev, one_mul, mul_comm] using d
  refine filter_all _ => ⟨¡pos, ¡?_, ⟨¡?midLeft, ¡?midRight⟩, ⟨¡?_, ¡?_⟩, ¡?_, ¡?_, ¡?_, ¡?_,
    ¡?kill, ¡?_, ¡?_, ¡?_⟩
  all_goals try simp only [small, large, tiny, budget, coeff]
  all_goals change @Ev _
  case midRight =>
    have hb : Ev (h ≤ m.L - m.b) := by ugrow [inf, sub_pos.mpr hm.mid.2]
    exact hb.mono (fun h => by rarith [h])
  case midLeft => ugrow [inf, hm.mid.1]
  case kill => ugrow [inf, pos, d']
  all_goals ugrow [inf, pos]

section Bounds

variable {C h x : ℝ} {z : ℂ}
  (hm : m.Host) (ht : m.Tail C) (hf : m.Fine C h)

include hm hf

lemma Host.safe_right (hz : ‖z‖ ≤ 1)
    (x) (hx : x ∈ Icc 0 m.L) : Safe (h^5) (arc h z) (m.t x) := by
  refine ⟨arc_core hf.pos hf.lt.le (hz.trans (by norm_num)), hm.nonneg hx, .inl ?_⟩
  rw [arc_re]
  rarith [mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm z).trans hz))
    (pow_nonneg hf.pos.le 10)]

omit hm in
private lemma right (hz : ‖z‖ ≤ 1) : arc h z ∈ half := by
  change 0 < (arc h z).re
  rw [arc_re]
  have := hf.pos
  have := sub_nonneg.mpr ((Complex.re_le_norm z).trans hz)
  positivity

include ht

lemma Host.safe_mid (hz : ‖z‖ ≤ 3)
    (x) (hx : x ∈ Icc h (m.L-h)) : Safe (h^5) (arc h z) (m.t x) := by
  have h0 := hf.pos.le.trans hx.1
  have h1 := hx.2.trans (sub_le_self _ hf.pos.le)
  refine ⟨arc_core hf.pos hf.lt.le hz, hm.nonneg ⟨h0, h1⟩, .inr ?_⟩
  rcases le_total x m.b with hl|hl
  · exact hf.safe.1.trans ((by rarith [hx.1] : h/2 ≤ x/2).trans (hm.range ⟨h0, hl⟩).1)
  · exact le_of_mul_le_mul_left (hf.safe.2.trans
      ((by rarith [hx.2] : h ≤ m.L-x).trans (ht.low _ ⟨hl, h1⟩))) ht.pos

omit ht in
lemma wave_near {E : ℂ} (hx : x ∈ Icc 0 m.b)
    (hs : ∀ y ∈ Icc x m.b, Safe (h^5) E (m.t y))
    {r : ℝ} (hr : exp (-toll (m.t x) h E) ≤ r) (i j) :
    ‖m.wave m.b E x i j‖ ≤ m.L^m.p * (m.budget h*r) * coeff (h^5) := by
  have hp := hf.pos
  have hl := hm.length
  have b : 0 ≤ m.budget h := by unfold budget; positivity
  have he := hx.2.trans hm.mid.2.le
  apply wave_le he (hs x (left_mem_Icc.mpr hx.2))
  exact mul_le_mul (rpow_le_rpow (sub_nonneg.mpr he) (sub_le_self _ hx.1) hm.pos.le)
    ((hm.near hp hx hs).trans (mul_le_mul_of_nonneg_left hr b))
    (exp_pos _).le (by positivity)

lemma wave_far {E : ℂ} (hx : x ∈ Icc m.b m.L)
    (hs : ∀ y ∈ Icc m.b x, Safe (h^5) E (m.t y)) {r} (hr : m.L-x ≤ r) (i j) :
    ‖m.wave m.b E x i j‖ ≤ m.cap C * r^(1e22:ℝ) * coeff (h^5) := by
  apply wave_le hx.2 (hs x (right_mem_Icc.mpr hx.1))
  exact (hm.far ht hx hf.pitch hs).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (sub_nonneg.mpr hx.2) hr (by positivity)) (exp_pos _).le)

private lemma kill (hz : ‖z‖ ≤ 1) (hx : x ∈ Icc 0 m.L)
    (hxo : x ∉ Ioo h (m.L-h)) (hr : ‖z‖ ≤ 1/2 ∨ h^19 ≤ x) (i j) :
    ‖m.wave m.b (arc h z) x i j‖ ≤ small h := by
  rcases le_or_gt x h with hl|hl
  · apply le_trans _ hf.kill
    have hx' : x ∈ Icc 0 m.b := ⟨hx.1, hl.trans hf.mid.1⟩
    refine wave_near hm hf hx' (fun y hy => hm.safe_right hf hz y
      ⟨hx.1.trans hy.1, hy.2.trans hm.mid.2.le⟩) ?_ i j
    have ht0 := hm.nonneg hx
    have ht' := hm.range hx'
    have he : 0 ≤ (arc h z).re := le_of_lt (right hf hz)
    apply exp_le_exp.mpr
    apply neg_le_neg
    refine toll_high hf.pos ⟨ht0, by rarith [hl, ht'.2]⟩ he ?_
    rcases hr with hr|hr
    · rw [arc_re]
      have hl' : h^19 ≤ h^10 :=
        pow_le_pow_of_le_one hf.pos.le hf.lt.le (by decide)
      rarith [hl', ht0, pow_pos hf.pos 20, mul_le_mul_of_nonneg_right
        ((Complex.re_le_norm z).trans hr) (pow_nonneg hf.pos.le 10)]
    · rarith [hr, ht'.1, he, hx.1]
  · have hm' : m.L-h ≤ x := not_lt.mp (fun ha => hxo ⟨hl, ha⟩)
    apply le_trans _ hf.vanish
    exact wave_far hm ht hf ⟨hf.mid.2.trans hm', hx.2⟩ (fun y hy => hm.safe_right hf hz y
      ⟨hm.mid.1.le.trans hy.1, hy.2.trans hx.2⟩) (by rarith [hm']) i j

lemma Host.bounds : m.Bounds h (small h) (large h) (tiny h) where
  pos := hf.pos
  gap := by simpa using pow_lt_pow_right_of_lt_one₀ hf.pos hf.lt (by decide : 1 < 19)
  mid := hf.mid
  clean _ hz x hx := (hm.safe_mid ht hf hz.le x hx).clean
  right _ hz := right hf (by
    rcases hz with hz|rfl
    · rarith [hz]
    · simp)
  inner _ hz _ hx hxo := kill hm ht hf (by rarith [hz]) hx hxo (.inl hz.le)
  tip _ hx hxo := kill hm ht hf (by simp) ⟨(pow_nonneg hf.pos.le _).trans hx.1, hx.2⟩
    hxo (.inr hx.1)
  outer z hz x hx i j := by
    have hs := hm.safe_mid ht hf (by rarith [hz] : ‖z‖ ≤ 3)
    rcases le_total x m.b with hl|hl
    · apply le_trans _ hf.near
      rw [← mul_one (m.budget h)]
      exact wave_near hm hf ⟨hf.pos.le.trans hx.1, hl⟩
        (fun y hy => hs y ⟨hx.1.trans hy.1, hy.2.trans hf.mid.2⟩)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (toll_nn (hs x hx)))) i j
    · apply le_trans _ hf.far
      exact wave_far hm ht hf ⟨hl, hx.2.trans (sub_le_self _ hf.pos.le)⟩
        (fun y hy => hs y ⟨hf.mid.1.trans hy.1, hy.2.trans hx.2⟩)
        (sub_le_self _ (hm.mid.1.le.trans hl)) i j
  amp := by
    apply le_trans _ hf.budget
    exact hm.back hf.pos (by rw [arc_re, Complex.one_re]; rarith)
      (fun y hy => hm.safe_right hf (by simp) y ⟨hy.1, hy.2.trans hm.mid.2.le⟩)
  a_pos := rpow_pos_of_pos hf.pos _
  b_pos := rpow_pos_of_pos hf.pos _
  eps_pos := rpow_pos_of_pos hf.pos _
  gap₁ := hf.sep
  gap₂ := hf.decay

omit ht hf in
lemma Host.focus {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    ∀ᶠ h in 𝓝[>] 0, m.Focus (Icc u v) h := by
  obtain ⟨_, ht⟩ := hm.tail
  exact (hm.fine _).mono fun _ hf => (hm.bounds ht hf).focus hm.toRegular hu hv

end Bounds

/-! ## Layer approximation

At $x ≤ h^{19}$ our target is the tip wave. To evaluate this wave,
after factoring out the leading exponential, we use that the scaled
frequency, disc, rate and moments are close to their limiting values.
-/

section Layer

def scale (h : ℝ) : Fin 3 → ℝ := ![h^20, 1, h^10]

def column : Fin 3 → ℂ := ![2, -1, 2 * Complex.I]

def beam (h x : ℝ) : ℝ := exp (-x/h^20)

def freq (a : ℝ × ℂ) : ℂ := (a.1 : ℂ) + Complex.I

def speed (k : ℝ) (a : ℝ × ℂ) : ℂ :=
  2/(a.2*(freq a + a.2)) + a.1 * (k:ℂ) * Complex.I / a.2

def unit (a : ℝ × ℂ) : Fin 3 → ℂ :=
  ![-2*(freq a)^2, -2*freq a/(freq a + a.2), 2*freq a]

def rat (a : ℝ × ℂ) := freq a / a.2

def base : ℝ × ℂ := (0, Complex.I)

def freqData (h t : ℝ) : ℝ × ℂ :=
  (h^10, disc (arc h 1) t / (h:ℂ)^10)

variable {h t : ℝ}

lemma freq_base : freq base = Complex.I := by simp [freq, base]

lemma base_ne : base.2 ≠ 0 := Complex.I_ne_zero
lemma plus_ne : freq base + base.2 ≠ 0 := by
  rw [freq_base, show Complex.I + base.2 = 2*Complex.I from (two_mul _).symm]
  exact mul_ne_zero (by norm_num) base_ne

lemma speed_base (k) : speed k base = -1 := by
  rw [speed, freq_base]
  simp only [base, Complex.ofReal_zero, zero_mul, zero_div, add_zero, mul_add,
    Complex.I_mul_I]
  norm_num

lemma unit_base : unit base = column := by
  funext i
  fin_cases i
  · change -2*(freq base)^2 = 2
    rw [freq_base, Complex.I_sq]
    ring
  · change -2*freq base / _ = -1
    rw [div_eq_iff plus_ne, freq_base]
    simp only [base]
    ring
  · exact congrArg _ freq_base

lemma rat_base : rat base = 1 := by rw [rat, freq_base]; exact div_self base_ne

lemma fst_diff : DifferentiableAt ℝ (fun a => (a.1 : ℝ) : ℝ × ℂ → ℂ) base :=
  Complex.ofRealCLM.differentiableAt.comp _ differentiableAt_fst

lemma freq_diff : DifferentiableAt ℝ freq base :=
  fst_diff.add_const _

lemma speed_diff (k) : DifferentiableAt ℝ (speed k) base := by
  unfold speed
  simp only [div_eq_mul_inv]
  exact (((differentiableAt_snd.mul (freq_diff.add differentiableAt_snd)).inv
    (mul_ne_zero base_ne plus_ne)).const_mul _).add
    (((fst_diff.mul_const _).mul_const _).mul (differentiableAt_snd.inv base_ne))

lemma unit_diff (i) : DifferentiableAt ℝ (fun a => unit a i) base := by
  fin_cases i
  · exact (freq_diff.pow _).const_mul _
  · change DifferentiableAt ℝ (fun a => -2*freq a/(freq a + a.2)) base
    simp only [div_eq_mul_inv]
    exact (freq_diff.const_mul _).mul ((freq_diff.add differentiableAt_snd).inv plus_ne)
  · exact freq_diff.const_mul _

lemma rat_diff : DifferentiableAt ℝ rat base := by
  unfold rat
  simp only [div_eq_mul_inv]
  exact freq_diff.mul (differentiableAt_snd.inv base_ne)

lemma tip_freq : arc h 1 = (h:ℂ)^10 * freq (freqData h t) := by
  simp only [arc, freq, freqData, Complex.ofReal_pow]
  ring

lemma tip_disc (hh : 0 < h) :
    disc (arc h 1) t = (h:ℂ)^10 * (freqData h t).2 :=
  (mul_div_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast hh.ne'))).symm

lemma tip_plus (hh : 0 < h) :
    plus (arc h 1) t = (h:ℂ)^10 * (freq (freqData h t) + (freqData h t).2) := by
  rw [mul_add, ← tip_freq, ← tip_disc hh]; rfl

lemma tip_rate (hh : 0 < h) (k) :
    rate k (arc h 1) t = speed k (freqData h t) / (h:ℂ)^20 := by
  rw [rate, tip_disc hh, tip_plus hh, speed, show (freqData h t).1 = h^10 by rfl]
  have he : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [mul_mul_mul_comm, Complex.ofReal_pow, add_div]
  congr 1
  · rw [div_div, ← pow_add, mul_comm ((h:ℂ)^(10+10))]
  · simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp

lemma tip_unit (hh : 0 < h) (i) :
    vec (arc h 1) t i = scale h i * unit (freqData h t) i := by
  fin_cases i
  · change -2*(arc h 1)^2 = ((h^20:ℝ):ℂ) * (-2*(freq _)^2)
    rw [Complex.ofReal_pow, tip_freq (t := t)]
    ring
  · change -2*arc h 1 / plus _ _ = ((1:ℝ):ℂ) * (-2*freq _ / _)
    rw [tip_plus hh, tip_freq (t := t), mul_left_comm (-2:ℂ), mul_div_mul_left,
      Complex.ofReal_one, one_mul]
    exact pow_ne_zero _ (by exact_mod_cast hh.ne')
  · change 2*arc h 1 = ((h^10:ℝ):ℂ) * (2*freq _)
    rw [Complex.ofReal_pow, tip_freq (t := t)]
    ring

lemma tip_rat (hh : 0 < h) :
    arc h 1 / disc (arc h 1) t = rat (freqData h t) := by
  rw [tip_disc hh, tip_freq (t := t), mul_div_mul_left]
  · rfl
  · exact pow_ne_zero _ (by exact_mod_cast hh.ne')

lemma tip_right (hh : 0 < h) : arc h 1 ∈ half := by
  change 0 < (arc h 1).re
  rw [arc_re, Complex.one_re, sub_self, zero_mul, zero_div, add_zero]
  positivity

lemma disc_err (hh : 0 < h) (hl : h ≤ 1) (ht : t ∈ Icc 0 (2*h^19)) :
    ‖disc (arc h 1) t - arc h 1‖ ≤ 16*h^19 := by
  have hs : Safe (h^5) (arc h 1) t := by
    refine ⟨arc_core hh hl (by norm_num), ht.1, .inl ?_⟩
    rw [arc_re, Complex.one_re]; rarith
  have hn : (disc (arc h 1) t - arc h 1) * plus (arc h 1) t = (t:ℂ)^2 := by
    rw [plus, add_comm, mul_comm, ← sq_sub_sq, disc_sq]
    ring
  have hb := congrArg norm hn
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hb
  apply le_of_mul_le_mul_right _ (show 0 < ‖plus (arc h 1) t‖ from
    lt_of_lt_of_le (by positivity) hs.plus_lower)
  rarith [hb, mul_le_mul_of_nonneg_left hs.plus_lower (pow_nonneg hh.le 19),
    pow_le_pow_left₀ ht.1 ht.2 2,
    pow_le_pow_of_le_one hh.le hl (by decide : 29 ≤ 38)]

lemma data_err (hh : 0 < h) (hl : h ≤ 1) (ht : t ∈ Icc 0 (2*h^19)) :
    ‖freqData h t - base‖ ≤ 17*h^9 := by
  have hcast : ‖(h:ℂ)‖ = h := by simp [abs_of_pos hh]
  rw [Prod.norm_def]
  apply max_le
  · change ‖h^10-0‖ ≤ _
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos (pow_pos hh _)]
    rarith [pow_le_pow_of_le_one hh.le hl (by decide : 9 ≤ 10), pow_pos hh 9]
  · change ‖(freqData h t).2 - Complex.I‖ ≤ _
    apply le_of_mul_le_mul_left _ (show 0 < ‖(h:ℂ)^10‖ by rw [norm_pow, hcast]; positivity)
    have e : arc h 1 - (h:ℂ)^10 * Complex.I = (h:ℂ)^20 := by
      rw [arc, Complex.ofReal_pow, Complex.ofReal_pow]; ring
    rw [← norm_mul, mul_sub, ← tip_disc hh]
    apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (arc h 1) _)
    rw [e, norm_pow, norm_pow, hcast]
    rarith [disc_err hh hl ht, pow_le_pow_of_le_one hh.le hl (by decide : 19 ≤ 20)]

private lemma transfer {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y, ‖y-x‖ ≤ 17*h^(n+1) → ‖f y - f x‖ ≤ 1/2*h^n := by
  obtain ⟨C, hc, hf⟩ := hf.isBigO_sub.exists_nonneg
  obtain ⟨r, hr, hf⟩ := Metric.eventually_nhds_iff.mp hf.bound
  filter_upwards [self_mem_nhdsWithin,
    (show ContinuousAt (fun h : ℝ => 17*h^(n+1)) 0 by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hr)),
    (show ContinuousAt (fun h => C*(17*h)) 0 by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show C*(17*0) < 1/2 by rarith))] with h hp a b y hy
  apply le_trans (hf (show dist y x < r by rw [dist_eq_norm]; exact hy.trans_lt a))
  change C * ‖y-x‖ ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left hy hc)
  change C*(17*h) < 1/2 at b
  rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_assoc C]
  exact mul_le_mul_of_nonneg_right b.le (pow_nonneg (le_of_lt hp) _)

def err (m : Medium) (h x : ℝ) :=
  m.flow 0 (arc h 1) x + (x:ℂ)/(h:ℂ)^20

def SmallLayer (m : Medium) (h : ℝ) : Prop := 0 < h ∧ h ≤ 1 ∧ h^19 ≤ m.b

lemma Host.smallLayer (hm : m.Host) : ∀ᶠ h in 𝓝[>] 0, m.SmallLayer h := by
  filter_upwards [hm.fine 0] with h hf
  exact ⟨hf.pos, hf.lt.le,
    (pow_le_of_le_one hf.pos.le hf.lt.le (by decide)).trans hf.mid.1⟩

variable {x : ℝ}

lemma SmallLayer.le (hs : m.SmallLayer h) (hx : x ∈ Icc 0 (h^19)) :
    x ∈ Icc 0 m.b :=
  ⟨hx.1, hx.2.trans hs.2.2⟩

lemma SmallLayer.range (hs : m.SmallLayer h) (hm : m.Host) (hx : x ∈ Icc 0 (h^19)) :
    m.t x ∈ Icc 0 (2*h^19) :=
  ⟨by rarith [(hm.range (hs.le hx)).1, hx.1], by rarith [(hm.range (hs.le hx)).2, hx.2]⟩

lemma Host.flow_err (hm : m.Host) :
    ∀ᶠ h in 𝓝[>] 0, ∀ x ∈ Icc 0 (h^19), ‖m.err h x‖ ≤ h^7 := by
  filter_upwards [hm.smallLayer, transfer (speed_diff m.k) 8] with h hs hf x hx
  have hh := hs.1
  have hr := tip_right hh
  have hi := hm.cont_rate (uIcc_subset_Icc
    (left_mem_Icc.mpr hm.length.le)
    (show x ∈ Icc 0 m.L from ⟨hx.1, (hs.le hx).2.trans hm.mid.2.le⟩))
    (fun _ _ => clean_half hr _)
  have hc : (x:ℂ)/(h:ℂ)^20 = ∫ _ in (0:ℝ)..x, 1/(h:ℂ)^20 := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_div_assoc, mul_one]
  rw [err, flow, hc, ← intervalIntegral.integral_add hi.intervalIntegrable
    intervalIntegrable_const]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1/2*h^8/h^20) ?_) ?_
  · intro y hy
    rw [uIoc_of_le hx.1] at hy
    rw [tip_rate hh, ← add_div, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hh, ← sub_neg_eq_add, ← speed_base m.k]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact hf _ (data_err hh hs.2.1 (hs.range hm ⟨hy.1.le, hy.2.trans hx.2⟩))
  · rw [sub_zero, abs_of_nonneg hx.1, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hh _)]
    rarith [mul_le_mul_of_nonneg_left hx.2 (pow_nonneg hh.le 8), pow_nonneg hh.le 27]

lemma scale_bound (hh : 0 < h) (hl : h ≤ 1) (i) : h^20 ≤ scale h i := by
  fin_cases i
  · exact le_rfl
  · exact pow_le_one₀ hh.le hl
  · exact pow_le_pow_of_le_one hh.le hl (by decide)

lemma scale_pos (hh : 0 < h) (hl : h ≤ 1) (i) : 0 < scale h i :=
  (pow_pos hh 20).trans_le (scale_bound hh hl i)

def arg (m : Medium) (h x : ℝ) := (freqData h (m.t x), x, m.err h x)

def peak := (base, (0:ℝ), (0:ℂ))

lemma Host.near_peak (hm : m.Host) :
    ∀ᶠ h in 𝓝[>] 0, ∀ x ∈ Icc 0 (h^19), ‖m.arg h x - peak‖ ≤ 17*h^7 := by
  filter_upwards [hm.smallLayer, hm.flow_err] with h hs he x hx
  have hf : ∀ n : ℕ, 7 ≤ n → h^n ≤ h^7 :=
    fun _ => pow_le_pow_of_le_one hs.1.le hs.2.1
  have hp : h^7 ≤ 17*h^7 := by rarith [pow_nonneg hs.1.le 7]
  rw [Prod.norm_def]
  refine max_le ((data_err hs.1 hs.2.1 (hs.range hm hx)).trans ?_) ?_
  · rarith [hf 9 (by decide)]
  · rw [Prod.norm_def]
    apply max_le
    · change ‖x-0‖ ≤ _
      rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact (hx.2.trans (hf _ (by decide))).trans hp
    · change ‖m.err _ _ - 0‖ ≤ _
      rw [sub_zero]
      exact (he x hx).trans hp

def image (Z : ℝ → ℝ) (i j : Fin 3) (a : (ℝ × ℂ) × ℝ × ℂ) : ℂ :=
  (Z a.2.1 : ℂ) * Complex.exp a.2.2 * rat a.1 * unit a.1 i * unit a.1 j

variable {Z : ℝ → ℝ}

lemma image_peak (hz : Z 0 = 1) (i j) :
    image Z i j peak = column i * column j := by
  simp [image, peak, unit_base, rat_base, hz]

lemma image_diff (hz : DifferentiableAt ℝ Z 0) (i j) :
    DifferentiableAt ℝ (image Z i j) peak := by
  have hd := Complex.ofRealCLM.differentiableAt.comp _ hz
  have z := differentiableAt_snd (𝕜 := ℝ) (p := peak)
  have w := differentiableAt_fst (𝕜 := ℝ) (p := peak)
  have a := (hd.comp (f := fun p => p.2.1) peak z.fst).mul z.snd.cexp
  have b := rat_diff.comp (f := Prod.fst) peak w
  have c l := (unit_diff l).comp (f := Prod.fst) peak w
  exact ((a.mul b).mul (c i)).mul (c j)

lemma image_tip (hh : 0 < h) (i j) :
    (Z x : ℂ) * m.wave 0 (arc h 1) x i j =
    (scale h i * scale h j : ℝ) * beam h x *
      image (fun y => Z y * m.weight y) i j (m.arg h x) := by
  have e : Complex.exp (m.flow 0 (arc h 1) x) =
      beam h x * Complex.exp (m.err h x) := by
    rw [beam, Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_pow, neg_div, err, neg_add_eq_sub, add_sub_cancel_right]
  rw [wave, tip_unit hh, tip_unit hh, tip_rat hh, image, e]
  simp only [arg, Complex.ofReal_mul]
  ring

lemma beam_bound (hh : 0 < h) (hx : 0 ≤ x) : beam h x ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by rarith [hx]) (by positivity))⟩

def aim (h x : ℝ) (i j : Fin 3) : ℂ :=
  (scale h i * scale h j : ℝ) * beam h x * (column i * column j)

structure Capture (m : Medium) (K : Set ℝ) (h : ℝ) (Z : ℝ → ℝ) (g : ℝ → ℂ) : Prop where
  test : Test K g
  far : ∀ x ∈ Icc (h^19) m.L, ∀ i j, ‖m.packet K g x i j‖ ≤ h^250
  near : ∀ x ∈ Icc 0 (h^19), ∀ i j, ‖Z x * m.packet K g x i j - aim h x i j‖ ≤
    scale h i * scale h j * h^6

private lemma loose (C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^250 ≤ h^20*h^20 * (1/2*h^6) := by
  apply eventually_iff_near.mpr
  intro h hh
  have he : Ev (0 < h) := hh.mem_of_within
  ugrow [he, near_zero_iff.mp hh.of_within]

theorem Host.capture {u v : ℝ} (hm : m.Host) (hu : 0 < u) (hv : u < v)
    (hz : Z 0 * m.weight 0 = 1)
    (hd : DifferentiableAt ℝ Z 0) :
    ∀ᶠ h in 𝓝[>] 0, ∃ g, m.Capture (Icc u v) h Z g := by
  have dw : DifferentiableAt ℝ m.weight 0 :=
    (differentiableAt_id.const_sub _).rpow_const (.inl (by simpa using hm.length.ne'))
  have q := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    transfer (image_diff (hd.mul dw) i j) 6
  let C := ‖Z 0‖+1
  obtain ⟨r, hr, hz'⟩ := Metric.eventually_nhds_iff.mp (hd.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one ‖Z 0‖)))
  filter_upwards [hm.focus hu hv, q, hm.near_peak, hm.smallLayer, loose C,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with h foc trans near hs fee hhr
  obtain ⟨g, test, hg⟩ := foc
  refine ⟨g, test, ?_, ?_⟩
  · exact fun x hx i j => (hg x ⟨(pow_nonneg hs.1.le _).trans hx.1, hx.2⟩ i j).2 hx.1
  intro x hx i j
  have hp := hs.1
  have ai := scale_bound hp hs.2.1 i
  have aj := scale_bound hp hs.2.1 j
  have bd := mul_le_mul ai aj (pow_nonneg hp.le _) ((pow_nonneg hp.le _).trans ai)
  have ae := ((mul_nonneg (pow_nonneg hp.le _) (pow_nonneg hp.le _))).trans bd
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (Z x * m.wave 0 (arc h 1) x i j) _)
  conv_rhs => rw [show h^6 = (1/2*h^6 + 1/2*h^6) by rarith, mul_add]
  apply add_le_add
  · have hh : ‖Z x‖ ≤ C := le_of_lt (hz' (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact (hx.2.trans (pow_le_of_le_one hp.le hs.2.1 (by decide))).trans_lt hhr))
    rw [← mul_sub, norm_mul, Complex.norm_real]
    refine le_trans ?_ (fee.trans (mul_le_mul_of_nonneg_right bd (by positivity)))
    exact mul_le_mul hh
      ((hg x ⟨hx.1, (hs.le hx).2.trans hm.mid.2.le⟩ i j).1 hx.2)
      (norm_nonneg _) ((norm_nonneg _).trans hh)
  · have ht := trans i j _ (near x hx)
    rw [image_peak hz] at ht
    have hb := beam_bound hp hx.1
    rw [image_tip hp, aim, ← mul_sub, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hb.1, abs_of_nonneg ae]
    exact mul_le_mul (mul_le_of_le_one_right ae hb.2) ht (norm_nonneg _) ae

end Layer

end Medium
end

/-! ## Building the optical depth on a shot -/

section

open Medium Set Filter Real
open scoped Topology FastInstances

section Factor

variable {f g : ℝ → ℝ}

private lemma shift (k : ℕ) (hf : ContDiffAt ℝ (k+1) f 0) (hz : f 0 = 0) :
    ∃ g, ContDiffAt ℝ k g 0 ∧ f =ᶠ[𝓝 0] fun x => x*g x := by
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp (hf.eventually (by simp))
  obtain ⟨K, hK, h, hs⟩ := exists_compact_subset ho hu
  obtain ⟨S, hr, he, -⟩ := PDE.exists_secant k hK (fun x hx => hU (hs hx))
  refine ⟨fun x => S (x, 0) 1, (hr.contDiffAt.comp _ (contDiffAt_id.prodMk
    contDiffAt_const)).clm_apply contDiffAt_const, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp h] with x hx
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  simpa only [hz, sub_zero] using he x hx 0 (interior_subset h)

private lemma oft (hg : ContDiffAt ℝ 1 g 0) :
    ∀ᶠ x in 𝓝 0, HasDerivAt g (deriv g x) x := by
  filter_upwards [hg.eventually (by decide)] with x hx
  exact (hx.differentiableAt (by decide)).hasDerivAt

variable (he : f =ᶠ[𝓝 0] fun x => x*g x)
include he

private lemma once (hg : ContDiffAt ℝ 1 g 0) :
    deriv f =ᶠ[𝓝 0] fun x => g x + x*deriv g x := by
  refine he.deriv.trans ?_
  filter_upwards [oft hg] with x hx
  exact ((hasDerivAt_id' x).mul hx).deriv.trans (by rarith)

private lemma first (hg : ContDiffAt ℝ 1 g 0) : deriv f 0 = g 0 := by
  simpa using (once he hg).self_of_nhds

private lemma twice (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv f) =ᶠ[𝓝 0] fun x => 2*deriv g x + x*deriv (deriv g) x := by
  have hc := hg.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)
  refine (once he hc).deriv.trans ?_
  filter_upwards [oft hc, oft (hg.derivWithin le_rfl)] with x hx hd
  exact (hx.add ((hasDerivAt_id' x).mul hd)).deriv.trans (by rarith)

private lemma second (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv f) 0 = 2*deriv g 0 := by
  simpa using (twice he hg).self_of_nhds

private lemma third (hg : ContDiffAt ℝ 3 g 0) :
    deriv (deriv (deriv f)) 0 = 3*deriv (deriv g) 0 := by
  rw [(twice he (hg.of_le (by decide))).deriv_eq]
  have hd : ContDiffAt ℝ 2 (deriv g) 0 := hg.derivWithin le_rfl
  have e := (oft (hd.of_le (by decide))).self_of_nhds
  have z := (oft (hd.derivWithin le_rfl)).self_of_nhds
  exact ((e.const_mul 2).add ((hasDerivAt_id' _).mul z)).deriv.trans (by rarith)

omit he

private lemma root {q : ℝ → ℝ}
    (hq : ContDiffAt ℝ 4 q 0) (hz : q 0 = 0) (hd : deriv q 0 = 0)
    (hdd : deriv (deriv q) 0 ∈ Ioo 0.49 0.51)
    (hddd : |deriv (deriv (deriv q)) 0| ≤ 1000) :
    ∃ a, ContDiffAt ℝ 2 a 0 ∧ a 0 ∈ Ioo (1/2:ℝ) 2 ∧ |deriv a 0| ≤ 1000 ∧
      ∀ᶠ x in 𝓝 0, 0 ≤ x → √(2*q x) = x*a x := by
  obtain ⟨g, hg, eg⟩ := shift 3 hq hz
  have gz : g 0 = 0 := (first eg (hg.of_le (by decide))).symm.trans hd
  obtain ⟨h, hh, eh⟩ := shift 2 hg gz
  rw [second eg (hg.of_le (by decide)), first eh (hh.of_le (by decide))] at hdd
  rw [third eg hg, second eh hh] at hddd
  have hp : 0 < 2*h 0 := by darith [hdd.1]
  have hl : 1/2 < √(2*h 0) := lt_sqrt_of_sq_lt (by darith [hdd.1])
  refine ⟨fun x => √(2*h x), (contDiffAt_const.mul hh).sqrt hp.ne', ⟨hl, ?_⟩, ?_, ?_⟩
  · rw [sqrt_lt hp.le (by norm_num)]
    darith [hdd.2]
  · have d := (hh.differentiableAt (by decide)).hasDerivAt
    rw [((d.const_mul 2).sqrt hp.ne').deriv, abs_div, div_le_iff₀ (by positivity)]
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 3 by norm_num)] at hddd
    rarith [hl, hddd, le_abs_self (2*√(2*h 0))]
  · filter_upwards [eg, eh] with x a b hx
    rw [a, b, show 2*(x*(x*h x)) = x^2 * (2*h x) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hx]

end Factor

structure Hall where
  s : Shot
  delta : ℝ
  eps : ℝ
  strip : ℝ
  ok : s.Double delta eps strip 0
  small : s.κ ≤ 1e-25
  smooth : ContDiffAt ℝ 4 s.E.q 0

namespace Hall

variable (H : Hall)

def L := H.s.Y-H.s.c
def Q (x : ℝ) : ℝ := if x < H.L then H.s.E.q x else H.s.I.q (H.s.Y-x)
def t (x : ℝ) := √(2*H.Q x)
def p := (3/2)/H.s.κ
def room (b k : ℝ) : Medium := ⟨H.L, H.t, H.p, k, b⟩
def Z (x : ℝ) := H.s.E.R x ^ 2 / (H.L-x)^H.p / H.s.E.R 0 ^ 2

lemma h_zero : H.s.h = 0 := H.ok.h_zero le_rfl

lemma length : 0 < H.L := by
  have hh := H.ok.c_lt
  unfold L
  rarith [hh, H.h_zero]

variable {x : ℝ}

lemma freeze (hx : x ∈ Ico 0 H.L) : H.s.E.FrozenAt x :=
  H.ok.frozenE x (by rarith [hx.1, H.ok.b_range.1]) hx.2

lemma seam (hx : x ∈ Ioo 0 H.L) : H.s.Match (H.s.Y-x) x := by
  simpa using H.ok.matching (H.s.Y-x)
    (by have := hx.2; unfold L at this; rarith [this]) (by rarith [H.h_zero, hx.1])

lemma here (hx : x < H.L) : H.Q x = H.s.E.q x := ite_eq_left hx

lemma there (hx : 0 < x) : H.Q x = H.s.I.q (H.s.Y-x) := by
  unfold Q
  split
  case isTrue hl => exact (H.seam ⟨hx, hl⟩).q
  · rfl

lemma Q_cont (hx : x ∈ Ico 0 H.L) : ContinuousAt H.Q x :=
  (H.freeze hx).dq.continuousAt.congr
    ((gt_mem_nhds hx.2).mono (fun _ hy => (H.here hy).symm))

lemma pos (hx : x ∈ Ioo 0 H.L) : 0 < H.Q x := by
  rw [H.here hx.2]
  exact H.ok.qE_pos x (H.h_zero.trans_lt hx.1) hx.2

lemma at_zero : H.Q 0 = 0 := (H.here H.length).trans H.ok.value

lemma Q_nonneg (hx : x ∈ Ico 0 H.L) : 0 ≤ H.Q x := by
  rcases hx.1.eq_or_lt with rfl|hl
  · exact H.at_zero.ge
  · exact (H.pos ⟨hl, hx.2⟩).le

lemma fold : H.s.Y - H.L = H.s.c := sub_sub_cancel ..

lemma at_end : H.Q H.L = 0 := by rw [H.there H.length, H.fold, H.ok.qI_c]

lemma across : H.s.I.FrozenAt (H.s.Y-H.L) :=
  H.ok.frozenI _ (H.fold.trans_lt H.ok.c_lt)

lemma end_deriv : HasDerivAt H.Q (-H.s.κ) H.L := by
  have d := H.across.dq.comp H.L ((hasDerivAt_id' H.L).const_sub H.s.Y)
  rw [mul_neg_one, H.fold] at d
  exact d.congr_of_eventuallyEq ((lt_mem_nhds H.length).mono fun _ hy => H.there hy)

lemma t_cont : ContinuousOn H.t (Icc 0 H.L) := by
  suffices ContinuousOn H.Q (Icc 0 H.L) from (continuousOn_const.mul this).sqrt
  intro x hx
  rcases hx.2.eq_or_lt with rfl|hl
  · exact H.end_deriv.continuousAt.continuousWithinAt
  · exact (H.Q_cont ⟨hx.1, hl⟩).continuousWithinAt

lemma p_pos : 0 < H.p := div_pos (by norm_num) H.ok.κ_pos

lemma Z_diff : DifferentiableAt ℝ H.Z 0 := by
  have dw := (differentiableAt_id (𝕜 := ℝ) (x := (0:ℝ))).const_sub H.L
  have hp : 0 < H.L - 0 := by simpa using H.length
  exact ((((H.freeze ⟨le_rfl, H.length⟩).dR.differentiableAt.pow 2).div
    (dw.rpow_const (.inl hp.ne')) (rpow_pos_of_pos hp _).ne').div_const _)

lemma Z_start (b k) : H.Z 0 * (H.room b k).weight 0 = 1 := by
  change _ * (H.L-0)^H.p = _
  have hr := (H.freeze ⟨le_rfl, H.length⟩).R_pos
  rw [Z, div_mul_eq_mul_div, div_mul_cancel₀, div_self]
  · positivity
  · exact (rpow_pos_of_pos (by simpa using H.length) _).ne'

lemma t_sq (hx : x ∈ Ico 0 H.L) : H.t x ^ 2 = 2*H.Q x :=
  sq_sqrt (mul_nonneg (by norm_num) (H.Q_nonneg hx))

lemma t_pos (hx : x ∈ Ioo 0 H.L) : 0 < H.t x :=
  sqrt_pos.mpr (mul_pos (by norm_num) (H.pos hx))

lemma starts : ∃ b ∈ Ioo 0 H.L, b ≤ 1 ∧ ∀ k, ∃ j, (H.room b k).Double j := by
  have hs : deriv H.s.E.q 0 = 0 := by
    rw [(H.freeze ⟨le_rfl, H.length⟩).dq.deriv, H.ok.k_zero, neg_zero]
  obtain ⟨a, ha, hp, hd, he⟩ := root H.smooth H.ok.value hs
    (H.ok.convex _ (by rw [abs_zero]; rarith [H.ok.b_range.1])) H.ok.third
  let t x := x*a x
  have ht : ContDiffAt ℝ 2 t 0 := contDiffAt_id.mul ha
  have ev : t =ᶠ[𝓝 0] fun x => x*a x := .refl ..
  let v := deriv t
  have hv : ContDiffAt ℝ 1 v 0 := ht.derivWithin le_rfl
  have hv0 : v 0 ∈ Ioo (1/2:ℝ) 2 := by
    simpa only [v, first ev (ha.of_le (by decide))] using hp
  let j x := (v x)⁻¹
  have vpos : 0 < v 0 := by rarith [hv0.1]
  have hj : ContDiffAt ℝ 1 j 0 := hv.inv vpos.ne'
  have jl : |deriv j 0| < 1e6 := by
    have dd := ((hv.differentiableAt (by decide)).hasDerivAt.inv vpos.ne').deriv
    change deriv j 0 = _ at dd
    rw [dd, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos vpos),
      div_lt_iff₀ (sq_pos_of_pos vpos)]
    have eq : deriv v 0 = 2*deriv a 0 := second ev ha
    rw [eq, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    darith [hv0.1, hd, sq_nonneg (v 0 - 1/2)]
  have evt : ∀ᶠ x in 𝓝 0,
      x < H.L ∧ x < 1 ∧ (0 ≤ x → H.t x = t x) ∧ a x ∈ Ioo (1/2) 2 ∧
      v x ∈ Ioo (1/2) 2 ∧ HasDerivAt t (v x) x ∧
      HasDerivAt j (deriv j x) x ∧ |deriv j x| < 1e6 := by
    have hd' : ContDiffAt ℝ 0 (deriv j) 0 := hj.derivWithin (by decide)
    filter_upwards [gt_mem_nhds H.length, gt_mem_nhds zero_lt_one, he,
      ha.continuousAt.eventually (isOpen_Ioo.mem_nhds hp),
      hv.continuousAt.eventually (isOpen_Ioo.mem_nhds hv0),
      oft (ht.of_le (by decide)), oft hj,
      hd'.continuousAt.abs.eventually (gt_mem_nhds jl)]
      with x xl x1 he a' v' dt dj dj'
    refine ⟨xl, x1, fun nn => ?_, a', v', dt, dj, dj'⟩
    rw [Hall.t, H.here xl]
    exact he nn
  obtain ⟨b, hb, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds evt)
  obtain ⟨hb₁, hb₂, -⟩ := sub (right_mem_Icc.mpr hb.le)
  refine ⟨b, ⟨hb, hb₁⟩, hb₂.le, fun k => ⟨j, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨-, -, e, h, -⟩ := sub hx
    change H.t x ∈ _
    rw [e hx.1]
    unfold t
    constructor
    · rarith [mul_le_mul_of_nonneg_left h.1.le hx.1]
    · rarith [mul_le_mul_of_nonneg_left h.2.le hx.1]
  · intro x hx
    obtain ⟨-, -, -, -, h, -⟩ := sub hx
    have hp' : 0 < v x := by rarith [h.1]
    rw [show j x = 1/v x by rw [one_div]]
    exact ⟨(le_div_iff₀ hp').mpr (by rarith [h.2]), (div_le_iff₀ hp').mpr (by rarith [h.1])⟩
  · intro x hx
    obtain ⟨-, -, -, -, -, dt, -⟩ := sub hx
    rw [show (j x)⁻¹ = v x by exact inv_inv _]
    exact dt.hasDerivWithinAt.congr_of_mem (fun y hy => (sub hy).2.2.1 hy.1) hx
  · intro x hx
    obtain ⟨-, -, -, -, -, -, dj, dh⟩ := sub hx
    exact ⟨_, dj.hasDerivWithinAt, dh.le⟩

private lemma cap {b L : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Ico b L))
    (he : ∃ c, ∀ᶠ x in 𝓝[<] L, f x ≤ c) :
    ∃ c, ∀ x ∈ Ico b L, f x ≤ c := by
  obtain ⟨c, he⟩ := he
  obtain ⟨a, ha, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨d, hd⟩ := isCompact_Icc.bddAbove_image
    (hc.mono (show Icc b a ⊆ Ico b L from fun _ hx => ⟨hx.1, hx.2.trans_lt ha⟩))
  refine ⟨max d c, fun x hx => ?_⟩
  rcases le_or_gt x a with hl|hl
  · exact le_max_of_le_left (hd (mem_image_of_mem _ ⟨hx.1, hl⟩))
  · exact le_max_of_le_right (h ⟨hl, hx.2⟩)

lemma ending : ∀ᶠ x in 𝓝[<] H.L, x ∈ Ioo 0 H.L := Ioo_mem_nhdsLT H.length

lemma ratio : Tendsto (fun x => (H.L-x)/H.Q x) (𝓝[<] H.L) (𝓝 H.s.κ⁻¹) := by
  have h := (H.end_deriv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE _)).neg
  rw [neg_neg] at h
  refine (h.inv₀ H.ok.κ_pos.ne').congr' (.of_forall fun x => ?_)
  simp [slope_def_field, H.at_end]
  rw [← neg_div, neg_sub]

variable {b : ℝ}

lemma ratio_bound (hb : 0 < b) :
    ∃ c, ∀ x ∈ Ico b H.L, (H.L-x)/H.Q x ≤ c := by
  apply cap
  · intro x hx
    exact (((continuousAt_const.sub continuousAt_id).div
      (H.Q_cont ⟨hb.le.trans hx.1, hx.2⟩) (H.pos ⟨hb.trans_le hx.1, hx.2⟩).ne')).continuousWithinAt
  · exact ⟨_, H.ratio.eventually (ge_mem_nhds (lt_add_one _))⟩

lemma deep : 1e24 < H.s.κ⁻¹ := by
  rw [← one_div, lt_div_iff₀ H.ok.κ_pos]
  darith [H.small]

lemma tail (hb : 0 < b) (k) : ∃ c, (H.room b k).Tail c := by
  obtain ⟨a, ha⟩ := H.ratio_bound hb
  obtain ⟨s, hs⟩ := isCompact_Icc.bddAbove_image H.t_cont
  let f x := (5/2)/(H.t x)^2 - (H.p-1e22)/(H.L-x)
  have hc : ContinuousOn f (Ico b H.L) := by
    have hct : ContinuousOn H.t (Ico b H.L) :=
      H.t_cont.mono (fun _ hx => ⟨hb.le.trans hx.1, hx.2.le⟩)
    exact (continuousOn_const.div (hct.pow 2)
      (fun x hx => (pow_pos (H.t_pos ⟨hb.trans_le hx.1, hx.2⟩) _).ne')).sub
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun x hx => (sub_pos.mpr hx.2).ne'))
  have he : ∀ᶠ x in 𝓝[<] H.L, f x ≤ 0 := by
    have gap : H.s.κ⁻¹ < (H.p-1e22)/(5/4) := by
      rw [p, div_eq_mul_inv (3/2)]
      darith [H.deep]
    filter_upwards [H.ending, H.ratio.eventually (ge_mem_nhds gap)] with x hx h
    rw [div_le_iff₀ (H.pos hx)] at h
    unfold f
    rw [sub_nonpos, div_le_div_iff₀ (pow_pos (H.t_pos hx) 2) (sub_pos.mpr hx.2),
      H.t_sq (Ioo_subset_Ico_self hx)]
    rarith [h]
  obtain ⟨d, hd⟩ := cap hc ⟨_, he⟩
  let c := max (max d (|a| *s/2)) 1
  have hc' := le_max_right (max d (|a| *s/2)) 1
  refine ⟨c, hc', ?_, ?_⟩
  · intro x hx
    change H.L - x ≤ c * H.t x
    rcases (show x ≤ H.L from hx.2).eq_or_lt with rfl|hl
    · rw [sub_self]
      exact mul_nonneg (zero_le_one.trans hc') (sqrt_nonneg _)
    have hz : x ∈ Ioo 0 H.L := ⟨hb.trans_le hx.1, hl⟩
    have h := (div_le_iff₀ (H.pos hz)).mp ((ha x ⟨hx.1, hl⟩).trans (le_abs_self a))
    have ht : |a| *H.t x/2 ≤ c :=
      le_max_of_le_left (le_max_of_le_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs (mem_image_of_mem _ ⟨hz.1.le, hl.le⟩)) (abs_nonneg _))
        (by norm_num)))
    rarith [h, mul_le_mul_of_nonneg_right ht (H.t_pos hz).le,
      congrArg (|a| * ·) (H.t_sq (Ioo_subset_Ico_self hz))]
  · intro x hx
    exact (sub_le_iff_le_add'.mp (hd _ hx)).trans
      (add_le_add le_rfl (le_max_of_le_left (le_max_left ..)))

theorem hosts : ∃ b, ∀ k, (H.room b k).Host := by
  obtain ⟨_, hb, hb', h⟩ := H.starts
  exact ⟨_, fun k => ⟨⟨hb, H.p_pos, H.t_cont⟩, hb', h k, H.tail hb.1 k⟩⟩

lemma attenuation : ∃ c, 0 ≤ c ∧ ∀ x ∈ Ico 0 H.L, H.Z x ≤ c * (H.L-x)^2 := by
  let f x := 2*log (H.s.E.R x) - (H.p+2)*log (H.L-x)
  let g x := -(2*H.s.E.l x) + (H.p+2)/(H.L-x)
  have d x (hx : x ∈ Ico 0 H.L) : HasDerivAt f (g x) x := by
    have h := H.freeze hx
    have dh := ((h.dR.log h.R_pos.ne').const_mul 2).sub
      ((((hasDerivAt_id' x).const_sub H.L).log (sub_pos.mpr hx.2).ne').const_mul (H.p+2))
    rw [mul_div_cancel_right₀ _ h.R_pos.ne', ← mul_div_assoc, mul_neg_one, neg_div,
      sub_neg_eq_add, mul_neg] at dh
    exact dh
  have hc : ContinuousOn f (Ico 0 H.L) :=
    fun x hx => (d x hx).continuousAt.continuousWithinAt
  have hl : Tendsto (fun x => 2*(H.s.E.l x*(H.L-x))) (𝓝[<] H.L) (𝓝 (2*(1*H.s.κ⁻¹))) := by
    have hcont : ContinuousAt (fun x => H.s.I.P (H.s.Y-x)) H.L :=
      H.across.dP.continuousAt.comp (f := fun x => H.s.Y-x)
        (continuousAt_const.sub continuousAt_id)
    have hp := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio H.L))
    have e : H.s.I.P (H.s.Y-H.L) = 1 := by rw [H.fold, Radial.P, H.ok.qI_c, zero_mul, sub_zero]
    rw [e] at hp
    refine ((hp.mul H.ratio).const_mul 2).congr' ?_
    filter_upwards [H.ending] with x hx
    rw [H.there hx.1, (H.seam hx).l]; ring
  have gap : H.p+2 < 2*(1*H.s.κ⁻¹) := by
    rw [p, div_eq_mul_inv]
    darith [H.deep]
  have evt : ∀ᶠ x in 𝓝[<] H.L, x ∈ Ico 0 H.L ∧ g x ≤ 0 := by
    filter_upwards [H.ending, hl.eventually (le_mem_nhds gap)] with x hx h
    refine ⟨Ioo_subset_Ico_self hx, ?_⟩
    unfold g
    rw [add_comm, ← sub_eq_add_neg, sub_nonpos, div_le_iff₀ (sub_pos.mpr hx.2), mul_assoc]
    exact h
  obtain ⟨u, hu, h⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp evt
  have sub : Ico u H.L ⊆ Ico 0 H.L := fun _ hx => (h hx).1
  have anti : AntitoneOn f (Ico u H.L) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico ..) (hc.mono sub)
      (fun x hx => (d x (sub (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => (h (interior_subset hx)).2)
  have he : ∀ᶠ x in 𝓝[<] H.L, f x ≤ f u :=
    (show ∀ᶠ x in 𝓝[<] H.L, x ∈ Ico u H.L from Ico_mem_nhdsLT hu).mono fun _ hx =>
      anti (left_mem_Ico.mpr hu) hx hx.1
  obtain ⟨a, ha⟩ := cap hc ⟨_, he⟩
  refine ⟨exp a / H.s.E.R 0 ^ 2, by positivity, fun x hx => ?_⟩
  rw [Z, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have dp := sub_pos.mpr hx.2
  rw [div_le_iff₀ (rpow_pos_of_pos dp _)]
  rw [← log_le_log_iff (sq_pos_of_pos (H.freeze hx).R_pos) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_exp, log_pow, log_rpow dp]
  push_cast
  have := ha x hx
  unfold f at this
  rarith [this]

lemma Z_nonneg (hx : x < H.L) : 0 ≤ H.Z x := by
  unfold Z
  have := sub_pos.mpr hx
  positivity

lemma toll_bound :
    ∃ c, ∀ x ∈ Ioo 0 H.L, x^4 * (1+(H.s.E.q x ^ 2)⁻¹) * H.Z x ≤ c := by
  have hL := H.length
  obtain ⟨b, h⟩ := H.hosts
  obtain ⟨a, ha⟩ := H.ratio_bound (show 0 < b from (h 0).mid.1)
  let A := max (H.L^2 * a) (8*H.L)
  obtain ⟨c, hc, hz⟩ := H.attenuation
  refine ⟨c * (H.L^4 * H.L^2 + A^2), fun x hx => ?_⟩
  have hp := hx.1
  have dp := sub_pos.mpr hx.2
  have qp := H.pos hx
  have dl := sub_le_self H.L hp.le
  have core : x^2 * ((H.L-x) / H.Q x) ≤ A := by
    rcases le_total b x with hl|hl
    · exact le_max_of_le_left (mul_le_mul
        (pow_le_pow_left₀ hp.le hx.2.le _) (ha x ⟨hl, hx.2⟩) (by positivity) (by positivity))
    have hle : x^2 ≤ 8*H.Q x := by
      have hh : x/2 ≤ H.t x := ((h 0).range ⟨hp.le, hl⟩).1
      rarith [H.t_sq (Ioo_subset_Ico_self hx), pow_le_pow_left₀ (by positivity) hh 2]
    apply le_max_of_le_right
    rw [← mul_div_assoc, div_le_iff₀ qp, mul_right_comm (8:ℝ)]
    exact mul_le_mul hle dl dp.le (by positivity)
  rw [← H.here hx.2]
  apply le_trans (mul_le_mul_of_nonneg_left (hz x (Ioo_subset_Ico_self hx)) (by positivity))
  have p := mul_le_mul (pow_le_pow_left₀ hp.le hx.2.le 4) (pow_le_pow_left₀ dp.le dl 2)
    (by positivity) (by positivity)
  have t := mul_le_mul_of_nonneg_left (add_le_add p (pow_le_pow_left₀ (by positivity) core 2)) hc
  convert t using 1
  ring

end Hall

end

/-! ## Returning to real radiation -/

section
namespace Hall

open Medium Set Filter MeasureTheory
open scoped Topology ContDiff FastInstances

variable (H : Hall)
variable {x e : ℝ}

lemma real_disc (hx : x ∈ Ico 0 H.L) :
    disc e (H.t x) = (Radial.disc (H.s.E.q x) e : ℂ) := by
  rw [disc, ← Complex.ofReal_pow, ← Complex.ofReal_pow, H.t_sq hx, ← Complex.ofReal_add,
    ← H.here hx.2, Radial.disc, Complex.sqrt_eq_real_add_ite,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (H.Q_nonneg hx))),
    Complex.ofReal_re, sub_self, add_self_div_two]
  simp

lemma real_plus (hx : x ∈ Ico 0 H.L) :
    plus e (H.t x) = (Radial.plus (H.s.E.q x) e : ℂ) := by
  rw [plus, H.real_disc hx, Radial.plus, Complex.ofReal_add]

lemma real_vec (hx : x ∈ Ico 0 H.L) (i) :
    vec e (H.t x) i = 2*e*(P H.s.E e x i:ℂ) := by
  fin_cases i
  · change -2*(e:ℂ)^2 = _ * ((-e:ℝ):ℂ)
    rw [Complex.ofReal_neg]; ring
  · change -2*e / plus e (H.t x) = _ * ((-1/Radial.plus .. : ℝ):ℂ)
    rw [H.real_plus hx, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]; ring
  · change 2*(e:ℂ) = _ * ((1:ℝ):ℂ)
    simp

lemma real_flow (b k) (hx : x ∈ Ico 0 H.L) (he : 0 < e) :
    (H.room b k).flow 0 e x = I H.s.E e x + k * Complex.I * (J H.s.E e x : ℂ) := by
  let f (k y : ℝ) := rate k e (H.t y)
  have sub : uIcc 0 x ⊆ Ico 0 H.L := by
    rw [uIcc_of_le hx.1]
    exact fun _ hz => ⟨hz.1, hz.2.trans_lt hx.2⟩
  have clean y := clean_half (show (e:ℂ) ∈ half from he) (H.t y)
  have hi (k) : ContinuousOn (f k) (uIcc 0 x) :=
    fun y hy => ((clean y).cont k).comp_continuousWithinAt
      ((H.t_cont.mono (sub.trans Ico_subset_Icc_self)) y hy)
  change (∫ y in (0:ℝ)..x, f k y) = _
  have hi₀ : (∫ y in (0:ℝ)..x, f 0 y) = (I H.s.E e x : ℂ) := by
    rw [I, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro y hy
    simp [f, rate, H.real_disc (sub hy), H.real_plus (sub hy)]
  rw [← hi₀, ← sub_eq_iff_eq_add', ← intervalIntegral.integral_sub
    (hi k).intervalIntegrable (hi 0).intervalIntegrable, J,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [f, rate, H.real_disc (sub hy), Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_zero]
  ring

variable {α : Type} [Fintype α]

def gain (e : ℝ) : ℝ := 4*e^3 / H.s.E.R 0 ^ 2

def shine (a : α → SO → ℂ) (G : α → ℝ → ℂ) (e : ℝ) (g : SO) :=
  H.gain e * (∑ l, G l e * a l g).re

def face (e x : ℝ) (i j : Fin 3) : ℝ :=
  H.s.E.R x ^ 2 * (P H.s.E e x i * P H.s.E e x j * Real.exp (I H.s.E e x) /
    Radial.disc (H.s.E.q x) e) * H.gain e

lemma real_wave (b k) (hx : x ∈ Ico 0 H.L) (he : 0 < e) (i j) :
    H.Z x * (H.room b k).wave 0 e x i j =
      H.face e x i j * Complex.exp (k * Complex.I * (J H.s.E e x : ℂ)) := by
  have rel : H.Z x * (H.room b k).weight x = H.s.E.R x ^ 2 / H.s.E.R 0 ^ 2 := by
    change _ * (H.L-x)^H.p = _
    rw [Z, div_mul_eq_mul_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _).ne']
  rw [wave, H.real_flow _ _ hx he, Complex.exp_add]
  change _ * (_ * (_/disc _ (H.t x)) * vec _ (H.t x) _ * vec _ (H.t x) _) = _
  rw [H.real_disc hx, H.real_vec hx, H.real_vec hx]
  simp only [← mul_assoc]
  rw [← Complex.ofReal_mul, rel, face, gain]
  push_cast
  ring

structure Modes (γ : ℝ → SO → SO) (n : ℕ) (F : SO → ℂ) where
  a : α → SO → ℂ
  k : α → ℝ
  poly : ∀ l, APoly n (a l)
  sum : ∀ g, F g = ∑ l, a l g
  move : ∀ l t g, a l (γ (-t) g) = Complex.exp (k l * Complex.I * (t:ℂ)) * a l g

variable {γ : ℝ → SO → SO} {n : ℕ} {F : SO → ℂ} (m : Modes (α := α) γ n F)
variable {u v b : ℝ} {G : α → ℝ → ℂ}

lemma shine_wave (hu : 0 < u) (hb : ∀ k, (H.room b k).Host)
    (ht : ∀ l, Test (Icc u v) (G l)) (hx : x ∈ Ico 0 H.L) (g) (i j) :
    W H.s.E (Icc u v) γ (H.shine m.a G) x g i j =
      (∑ l, (H.Z x * (H.room b (m.k l)).packet (Icc u v) (G l) x i j) * m.a l g).re := by
  let term l (e : ℝ) :=
    (H.Z x * (G l e * (H.room b (m.k l)).wave 0 e x i j)) * m.a l g
  have ci l : ContinuousOn (term l) (Icc u v) :=
    (continuousOn_const.mul ((ht l).1.continuous.continuousOn.mul
      ((hb _).cont_wave (Ico_subset_Icc_self hx) hu v i j))).mul continuousOn_const
  have ci' : ContinuousOn (fun e => ∑ l, term l e) (Icc u v) :=
    continuousOn_finsetSum _ fun l _ => ci l
  have hi := integral_re (μ := volume.restrict (Icc u v)) ci'.integrableOn_Icc
  rw [integral_finsetSum _ (fun l _ => (ci l).integrableOn_Icc)] at hi
  simp only [term, integral_mul_const, integral_const_mul] at hi
  refine Eq.trans ?_ hi
  rw [W, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro e he
  have fact : (H.face e x i j) * (∑ l, G l e * m.a l (γ (-J H.s.E e x) g)) =
      ∑ l, term l e := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [term]
    rw [m.move, mul_left_comm (H.Z x : ℂ),
      H.real_wave _ _ hx (hu.trans_le he.1)]
    ring
  change _ = (∑ l, term l e).re
  rw [← fact, Complex.re_ofReal_mul]
  simp only [amplitude, shine, face]
  ring

lemma shine_poly (e) : APoly n (H.shine m.a G e) := by
  have h : APoly n (fun g => ∑ l, G l e * m.a l g) :=
    IsPoly.sum (fun l _ => (m.poly l).const_mul _)
  exact (h.map Complex.reCLM.toLinearMap).const_mul _

lemma shine_smooth (ht : ∀ l, Test (Icc u v) (G l)) (g) :
    ContDiff ℝ ∞ (fun e => H.shine m.a G e g) := by
  have h : ContDiff ℝ ∞ (fun e => ∑ l, G l e * m.a l g) :=
    ContDiff.sum (fun l _ => (ht l).1.mul contDiff_const)
  have c : ContDiff ℝ ∞ H.gain := (contDiff_const.mul (contDiff_id.pow 3)).div_const _
  exact c.mul (Complex.reCLM.contDiff.comp h)

lemma Modes.bound :
    ∃ B, 0 ≤ B ∧ ∀ g, (∑ l, ‖m.a l g‖) ≤ B := by
  have c : Continuous (fun g => ∑ l, ‖m.a l g‖) := by
    apply continuous_finsetSum
    intro l _
    exact ((m.poly l).continuous (by
      rintro ⟨i, j⟩
      change Continuous (fun g : SO => g.val i j)
      exact continuous_subtype_val.matrix_elem i j)).norm
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image c.continuousOn
  exact ⟨max B 0, le_max_right .., fun g =>
    le_max_of_le_left (hB (mem_image_of_mem _ (mem_univ g)))⟩

variable {h B : ℝ}
  (cap : ∀ l, (H.room b (m.k l)).Capture (Icc u v) h H.Z (G l))
  (hu : 0 < u) (hb : ∀ k, (H.room b k).Host)
  (cost : ∀ g, (∑ l, ‖m.a l g‖) ≤ B)
include cap hu hb cost

lemma compare (hx : x ∈ Ico 0 H.L) (g) (i j) {D : ℝ} {a : ℂ} (hn : 0 ≤ D)
    (hd : ∀ l, ‖H.Z x * (H.room b (m.k l)).packet (Icc u v) (G l) x i j - a‖ ≤ D) :
    |W H.s.E (Icc u v) γ (H.shine m.a G) x g i j - (a * F g).re| ≤ D*B := by
  rw [H.shine_wave m hu hb (fun l => (cap l).test) hx, ← Complex.sub_re, m.sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply (Complex.abs_re_le_norm _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost g) hn)
  rw [Finset.mul_sum]
  apply norm_sum_le_of_le _
  intro l _
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (hd l) (norm_nonneg _)

lemma near (hp : 0 < h) (hl : h ≤ 1) (cheap : h^6*B ≤ h^5) (short : h^19 < H.L)
    (hx : x ∈ Icc 0 (h^19)) (g) (i j) :
    |W H.s.E (Icc u v) γ (H.shine m.a G) x g i j - (aim h x i j * F g).re| ≤
      scale h i * scale h j * h^5 := by
  have hc := (mul_pos (scale_pos hp hl i) (scale_pos hp hl j)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left cheap hc)
  rw [← mul_assoc]
  exact H.compare m cap hu hb cost ⟨hx.1, hx.2.trans_lt short⟩ g i j
    (mul_nonneg hc (by positivity)) (fun l => (cap l).near _ hx i j)

lemma far {d} (bound : ∀ x ∈ Ioo 0 H.L, x^4 * (1+(H.s.E.q x ^ 2)⁻¹) * H.Z x ≤ d)
    (hB : 0 ≤ B) (hp : 0 < h) (cheap : d*h^250*B ≤ (h^19)^4*h^110)
    (hx : x ∈ Ico (h^19) H.L) (g) (i j) :
    (1+(H.s.E.q x ^ 2)⁻¹) * |W H.s.E (Icc u v) γ (H.shine m.a G) x g i j| ≤ h^110 := by
  have xp := (pow_pos hp _).trans_le hx.1
  have hz := H.Z_nonneg hx.2
  have est := H.compare m cap hu hb cost ⟨xp.le, hx.2⟩ g i j (a := 0)
    (mul_nonneg hz (pow_nonneg hp.le 250)) (fun l => by
      rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
      exact mul_le_mul_of_nonneg_left ((cap l).far x (Ico_subset_Icc_self hx) i j) hz)
  rw [zero_mul, Complex.zero_re, sub_zero] at est
  apply le_of_mul_le_mul_left _ (pow_pos xp 4)
  rw [← mul_assoc]
  apply le_trans _ (cheap.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hp.le _) hx.1 _) (by positivity)))
  apply le_trans (mul_le_mul_of_nonneg_left est (by positivity))
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (bound x ⟨xp, hx.2⟩) (by positivity)) hB

omit cap hu hb cost
open Ultra

lemma Modes.norm_F (cost : ∀ g, (∑ l, ‖m.a l g‖) ≤ B) (g) : ‖F g‖ ≤ B := by
  rw [m.sum]
  exact (norm_sum_le _ _).trans (cost g)

lemma perform (hu : 0 < u) (hv : u < v)
    {A c : SO → ℝ} (ar : ∀ g, (F g).re = A g) (cr : ∀ g, (F g).im = 2*c g)
    (m : Modes (α := α) γ n F) :
    ∃ C, 0 < C ∧ ∀ᶠ h in 𝓝[>] 0, ∃ f, Good H.s.E n H.L (Icc u v) γ A c C h f := by
  obtain ⟨b, hb⟩ := H.hosts
  obtain ⟨d, bd⟩ := H.toll_bound
  obtain ⟨B, hB, cost⟩ := m.bound
  have low : ∀ᶠ h in 𝓝[>] 0, 0 < h ∧ h ≤ 1 ∧ h^19 < H.L ∧ h^6*B ≤ h^5 ∧
      d*h^250*B ≤ (h^19)^4*h^110 := by
    apply eventually_iff_near.mpr
    intro h hh
    have hp : Ev (0 < h) := hh.mem_of_within
    ugrow [hp, near_zero_iff.mp hh.of_within, H.length]
  have cap := eventually_all.mpr (fun l => (hb (m.k l)).capture hu hv (H.Z_start ..) H.Z_diff)
  refine ⟨1+4*B, by positivity, ?_⟩
  filter_upwards [cap, low] with h hc lo
  choose G hG using hc
  obtain ⟨hp, hl, short, cheap, cheap'⟩ := lo
  refine ⟨H.shine m.a G, H.shine_smooth m (fun l => (hG l).test), H.shine_poly m,
    ?_, fun _ hx => H.far m hG hu hb cost bd hB hp cheap' hx, ?_⟩
  · intro e he g
    simp [shine, fun l => (hG l).test.2 e he]
  intro x hx g
  have t := H.near m hG hu hb cost hp hl cheap short hx g
  have p := t 1 1
  have q := t 1 2
  have r := t 1 0
  have s := t 2 2
  simp [aim, column, scale, Complex.mul_re, Complex.mul_im, ar, cr, -Complex.ofReal_pow] at p q r s
  unfold beam at q r
  refine ⟨p, ?_, ?_, ?_⟩
  · convert q using 2 <;> ring
  · convert r using 2 <;> ring
  · have bb := beam_bound hp hx.1
    have ba : |A g| ≤ B := by
      rw [← ar]
      exact (Complex.abs_re_le_norm _).trans (m.norm_F cost g)
    have b : |4*A g*beam h x| ≤ 4*B := by
      rw [abs_mul, abs_mul, abs_of_nonneg bb.1]
      norm_num
      exact (mul_le_of_le_one_right (by positivity) bb.2).trans
        (mul_le_mul_of_nonneg_left ba (by norm_num))
    apply abs_le.mpr
    constructor <;> rarith [(abs_le.mp s).1, (abs_le.mp s).2,
      mul_le_mul_of_nonneg_left (abs_le.mp b).1 (pow_nonneg hp.le 20),
      mul_le_mul_of_nonneg_left (abs_le.mp b).2 (pow_nonneg hp.le 20),
      pow_le_pow_of_le_one hp.le hl (by decide :20≤25)]

theorem packet : EPacketAPI where
  exists_good {s δ ε b u v} hs hk hr hu hv {γ} hγ {n A c} hA hc := by
    let H : Hall := ⟨s, δ, ε, b, hs, hk, hr⟩
    let F (g) : ℂ := A g + 2*Complex.I * c g
    have hf : APoly n F := (hA.map Complex.ofRealCLM.toLinearMap).add
      ((hc.map Complex.ofRealCLM.toLinearMap).const_mul _)
    obtain ⟨α, _, k, a, poly, sum, move⟩ := hf.rot_modes 2 0 hγ.ang hγ.dir (by
      intro t g i j h₂ h₀
      fin_cases j
      · exact absurd rfl h₀
      · exact hγ.perp t g i
      · exact absurd rfl h₂)
    refine H.perform (F := F) hu hv (by simp [F]) (by simp [F])
      (α := α) ⟨a, fun l => -k l, poly, sum, ?_⟩
    intro l t g
    rw [move]
    push_cast
    ring_nf

end Hall
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Steer.Packet.Hall.packet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Packet
