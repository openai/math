module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Negligible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Near-full entropy with polylog error -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
open Probe RAb P3.Vol Real Filter Ops
open scoped ENNReal

variable {P : Probe.{0}} {X : P.RAb}

/-- Within a polylog of entropy growth at rate d. -/
def Quite (S : ℝ → X.Part) (d : ℝ) : Prop :=
  ∃ D : ℕ, ∀ᶠ t in atTop, ENNReal.ofReal (d*t - log t ^ D) ≤ h (S t) 0

variable {S : ℝ → X.Part} {d : ℝ}

lemma Quite.near (hs : Quite S d) : Near S d := by
  obtain ⟨D,g⟩ := hs
  intro s sd
  have b := (isLittleO_log_rpow_rpow_atTop D (by norm_num : (0:ℝ) < 1)).bound (sub_pos.mpr sd)
  filter_upwards [g,b,eventually_ge_atTop 0] with t ht hb tp
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ht
  rw [rpow_natCast, rpow_one, norm_of_nonneg tp] at hb
  linarith only [(le_abs_self _).trans hb]


private lemma cross (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (j₀ : ℕ) {t : ℝ} (ht : T j₀ ≤ t) :
    ∃ j ≥ j₀, T j ≤ t ∧ t ≤ T (j+1) := by
  by_contra! w
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop j₀).and (hT.eventually (eventually_gt_atTop t))).exists
  refine h.not_ge ?_
  clear h
  induction n,hn using Nat.le_induction with
  | base => exact ht
  | succ n hn ih => exact (w n hn ih).le

/-- Interpolate lower bounds on a slightly enlarged arithmetic progression. -/
lemma Quite.of (m : Monotone S) (hd : 0 ≤ d) {u : ℝ} (hu : 0 < u)
    (D r : ℕ) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (b : ∀ᶠ j : ℕ in atTop,
      ENNReal.ofReal (d * (j*u)) ≤ c + h (S (j*u + polylog D (j*r))) 0) :
    Quite S d := by
  let T (j : ℕ) := j*u + polylog D (j*r)
  have start (j : ℕ) : (j : ℝ)*u ≤ T j := le_add_of_nonneg_right (polylog_nonneg ..)
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono start (tendsto_natCast_atTop_atTop.atTop_mul_const hu)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp b

  refine ⟨D+1, ?_⟩
  let C := c.toReal + d*u + d*(2:ℝ)^D
  filter_upwards [eventually_ge_atTop (T j₀), eventually_ge_atTop 1, eventually_ge_atTop u,
    eventually_ge_atTop (2*r/u), tendsto_log_atTop.eventually (eventually_ge_atTop C),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht h1 hu' hr hc' hl
  obtain ⟨j,hj,lo,hi⟩ := cross T hT j₀ ht
  have j2 : ((j:ℝ)+1)*u ≤ 2*t := by linarith only [(start j).trans lo, hu']
  have n2 : ((((j+1)*r:ℕ) : ℝ)) ≤ t^2 := by
    push_cast
    rw [div_le_iff₀ hu] at hr
    apply le_of_mul_le_mul_right _ hu
    linarith only [mul_le_mul_of_nonneg_right j2 (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_right hr (show 0 ≤ t by linarith)]
  have z : log (((j+1)*r:ℕ) : ℝ) ≤ 2*log t := by
    rcases eq_or_ne ((j+1)*r) 0 with e|e
    · rw [e, Nat.cast_zero, log_zero]
      linarith only [hl]
    · simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) n2
  have v : polylog D ((j+1)*r) ≤ (2*log t)^D :=
    pow_le_pow_left₀ (log_natCast_nonneg _) z D
  change t ≤ ((j+1:ℕ):ℝ)*u + _ at hi
  rw [Nat.cast_add,Nat.cast_one] at hi

  rcases le_total 0 (d*t-log t^(D+1)) with pos | neg
  · refine (ENNReal.add_le_add_iff_left hc).mp
      (le_trans ?_ ((hj₀ j hj).trans (add_le_add le_rfl (h_mono_left (m lo) 0))))
    rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_add ENNReal.toReal_nonneg pos]
    apply ENNReal.ofReal_le_ofReal
    have q : 1 ≤ log t ^ D := one_le_pow₀ hl
    have su := mul_le_mul_of_nonneg_left q (show 0 ≤ c.toReal + d*u by positivity)
    unfold C at hc'
    rw [mul_pow] at v
    rw [pow_succ]
    linarith only [su, mul_le_mul_of_nonneg_right hc' (zero_le_one.trans q),
      mul_le_mul_of_nonneg_left hi hd, mul_le_mul_of_nonneg_left v hd]
  · rw [ENNReal.ofReal_of_nonpos neg]
    exact bot_le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
