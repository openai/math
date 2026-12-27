module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open MeasureTheory Filter Set P2 SharedCat
open scoped Cut ENNReal

variable {p : Nat.Primes}

namespace Phase

/-- Ordinary duration corresponding to exponent one. -/
def delta (q : Phase p) : ℝ := period p * Real.exp (-q.time)

theorem delta_pos (q : Phase p) : 0 < q.delta := mul_pos (period_pos _) (Real.exp_pos _)

theorem delta_le (q : Phase p) : q.delta ≤ period p :=
  mul_le_of_le_one_right (period_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr q.time_mem.1))

theorem lt_delta (q : Phase p) : period p / (p : ℝ) < q.delta := by
  rw [delta, div_eq_mul_inv, ← Real.exp_log (by exact_mod_cast p.2.pos : 0 < (p : ℝ)), ← Real.exp_neg]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg q.time_mem.2)) (period_pos _)

@[fun_prop]
theorem measurable_delta : Measurable (delta (p := p)) := by unfold delta; fun_prop

theorem integral_delta (p : Nat.Primes) : (∫ q : Phase p, delta q) = 1 - (p : ℝ)⁻¹ := by
  have hp := period_pos p
  have ex : (∫ t in Ico (0:ℝ) (period p), Real.exp (-t)) = 1 - (p:ℝ)⁻¹ := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Real.exp (-t))]
    · simp [period, Real.exp_neg, Real.exp_log (by exact_mod_cast p.2.pos : 0 < (p:ℝ))]
      ring
    · intro t _
      simpa using! ((hasDerivAt_id' t).neg.exp.neg)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  unfold delta
  rw [integral_const_mul,
    ← integral_map measurable_time.aemeasurable
      (f := fun t => Real.exp (-t)) (by fun_prop),
    measurePreserving_time.map_eq, uniform, integral_smul_measure,
    zero_add, ex, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, smul_eq_mul,
    mul_inv_cancel_left₀ hp.ne']

theorem mem_delta (p : Nat.Primes) : MemLp (delta (p := p)) ∞ :=
  MemLp.of_bound measurable_delta.aestronglyMeasurable (period p) (Eventually.of_forall fun q =>
    by rw [Real.norm_eq_abs, abs_of_pos q.delta_pos]; exact q.delta_le)

end Phase

namespace Duration

open Phase (period)

def delta (p : Nat.Primes) : Duration p := (Phase.mem_delta p).toLp _

theorem delta_ae (p : Nat.Primes) : delta p =ᵐ[volume] Phase.delta := (Phase.mem_delta p).coeFn_toLp

@[simp] theorem mass_delta (p : Nat.Primes) : mass (delta p) = 1 - (p : ℝ)⁻¹ := by
  rw [mass_eq, integral_congr_ae (delta_ae p), Phase.integral_delta]

theorem delta_nonneg (p : Nat.Primes) : 0 ≤ delta p := by
  rw [nonneg_iff]
  filter_upwards [delta_ae p] with q h
  exact h.symm ▸ q.delta_pos.le

def exponent (p : Nat.Primes) : ℝ →+o Duration p where
  toFun x := x • delta p
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b _
  monotone' _ _ h := smul_le_smul_of_nonneg_right h (delta_nonneg p)

@[simp] theorem exponent_one (p : Nat.Primes) : exponent p 1 = delta p := one_smul _ _

theorem exponent_ae (p : Nat.Primes) (x : ℝ) :
    exponent p x =ᵐ[volume] (fun q => x * q.delta) :=
  (Lp.coeFn_smul _ _).trans (by filter_upwards [delta_ae p] with q h using congrArg (x * ·) h)

@[simp] theorem mass_exponent (p : Nat.Primes) (x : ℝ) :
    mass (exponent p x) = x * (1 - (p : ℝ)⁻¹) := by rw [← mass_delta]; exact mass_smul _ _

@[simp] theorem exponent_le_exponent {x y : ℝ} :
    exponent p x ≤ exponent p y ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => (exponent p).monotone' h⟩
  have e : ∀ᵐ _ : Phase p, x ≤ y := by
    filter_upwards [le_iff.mp h, exponent_ae p x, exponent_ae p y] with q hq ex ey
    exact (mul_le_mul_iff_left₀ q.delta_pos).mp (by rwa [← ex, ← ey])
  exact e.exists.choose_spec

theorem const_le_exponent {x : ℝ} (hx : 0 ≤ x) :
    const p (x / p * period p) ≤ exponent p x := by
  rw [le_iff]
  filter_upwards [exponent_ae p x] with q e
  rw [const_apply, e, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left q.lt_delta.le hx

theorem exponent_le_const {x : ℝ} (hx : 0 ≤ x) :
    exponent p x ≤ const p (x * period p) := by
  rw [le_iff]
  filter_upwards [exponent_ae p x] with q e
  rw [const_apply, e]
  exact mul_le_mul_of_nonneg_left q.delta_le hx

theorem exists_le_exponent_nat (f : Duration p) : ∃ n : ℕ, f ≤ exponent p n := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
  obtain ⟨n, hn⟩ := exists_nat_gt (‖f‖ / period p * p)
  refine ⟨n, (le_abs_self f).trans ((abs_le_const_norm f).trans (le_trans ?_ (const_le_exponent (by positivity))))⟩
  exact const_le_const.mpr ((div_le_iff₀ (Phase.period_pos p)).mp ((le_div_iff₀ hp).mpr hn.le))

end Duration

namespace RefinedPole

def exponent (p : Nat.Primes) : ℝ →+o RefinedPole p :=
  ofDuration.comp (Duration.exponent p)

@[simp] theorem here_exponent (x : ℝ) : (exponent p x).here = Duration.exponent p x := rfl

@[simp] theorem away_exponent (x : ℝ) : (exponent p x).away = 0 := rfl

@[simp] theorem exponent_le_exponent {x y : ℝ} : exponent p x ≤ exponent p y ↔ x ≤ y :=
  (ofDuration_le_ofDuration _ _).trans Duration.exponent_le_exponent

@[simp] theorem mass_exponent [Mass Pole ℝ] (x : ℝ) :
    mass (exponent p x) = x * (1 - (p : ℝ)⁻¹) := by simp [mass_eq]

end RefinedPole

variable {I S : Type*}
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]

def durationPin (i : I) : Cut (Duration p) →+o Cut (Twist I (RefinedPole p) S) :=
  let f := (Twist.unaryHom (S := S) i).comp RefinedPole.ofDuration
  { toFun x := ⟨f x, _root_.map_nonneg f x.2⟩
    map_zero' := Subtype.ext (_root_.map_zero f)
    map_add' x y := Subtype.ext (map_add f x.val y.val)
    monotone' _ _ h := f.monotone' h }

def expPin (p : Nat.Primes) (i : I) : NNReal →+o Cut (Twist I (RefinedPole p) S) :=
  (durationPin i).comp
    { toFun x := ⟨Duration.exponent p x, _root_.map_nonneg _ x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' x y := Subtype.ext (map_add _ x.val y.val)
      monotone' _ _ h := (Duration.exponent p).monotone' h }

variable (i : I)

theorem coe_durationPin (d : Cut (Duration p)) :
    (durationPin (S := S) i d).val = Twist.unary i (RefinedPole.ofDuration d) := rfl

theorem coe_expPin (x : NNReal) :
    (expPin (S := S) p i x).val = Twist.unary i (RefinedPole.exponent p x) := rfl

@[simp] theorem durationPin_le {d d' : Cut (Duration p)} :
    durationPin (S := S) i d ≤ durationPin i d' ↔ d ≤ d' :=
  (Twist.unary_le_unary _ _ _).trans (RefinedPole.ofDuration_le_ofDuration _ _)

@[simp] theorem expPin_le {x y : NNReal} :
    expPin (S := S) p i x ≤ expPin p i y ↔ x ≤ y :=
  (Twist.unary_le_unary _ _ _).trans RefinedPole.exponent_le_exponent

theorem durationPin_le_expPin {d : Cut (Duration p)} {x : NNReal} :
    durationPin (S := S) i d ≤ expPin p i x ↔ d.val ≤ Duration.exponent p x :=
  durationPin_le i

theorem expPin_le_durationPin {d : Cut (Duration p)} {x : NNReal} :
    expPin (S := S) p i x ≤ durationPin i d ↔ Duration.exponent p x ≤ d.val :=
  durationPin_le i

theorem exists_durationPin_le_expPin_nat (d : Cut (Duration p)) :
    ∃ n : ℕ, durationPin (S := S) i d ≤ expPin p i n := by
  simp only [durationPin_le_expPin, NNReal.coe_natCast]
  exact Duration.exists_le_exponent_nat _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
