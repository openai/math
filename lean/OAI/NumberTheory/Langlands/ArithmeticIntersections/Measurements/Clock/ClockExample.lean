module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock
import Mathlib.Data.Nat.Factorial.Basic

/-! # The product clock -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock

open Filter

/-- An ultrafilter of indices `i`, on which `i+1` is eventually divisible by
every positive integer. -/
def EventuallyDivisible (V : UFrame ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ i in V.f, k ∣ i+1

theorem exists_eventuallyDivisible : ∃ V, EventuallyDivisible V := by
  let f (n : ℕ) := n.factorial - 1
  refine ⟨⟨UFrame.omega.ultra.map f⟩, fun k hk => ?_⟩
  change ∀ᶠ i in UFrame.omega.f, k ∣ f i + 1
  filter_upwards [(eventually_ge_atTop k).filter_mono UFrame.omega_le_atTop] with i hi
  rw [show f i + 1 = i.factorial from Nat.sub_add_cancel (Nat.factorial_pos i)]
  exact Nat.dvd_factorial hk hi

theorem EventuallyDivisible.free {V : UFrame ℕ} (h : EventuallyDivisible V) :
    V.f ≤ atTop :=
  tendsto_id'.mp (tendsto_atTop.2 fun k =>
    (h (k+1) (Nat.succ_pos _)).mono fun _ hi =>
      Nat.le_of_succ_le_succ (Nat.le_of_dvd (Nat.succ_pos _) hi))

variable (U V : UFrame ℕ) (h : EventuallyDivisible V)

def ratio (p : ℕ × ℕ) : ℕ :=
  max ((p.2+1) / (p.1+1)) 1

include h in
theorem ratio_ok (k : ℕ) (hk : 0 < k) :
    ∀ᶠ p in (U.prod V).f, k ∣ ratio p ∧ ratio p * (p.1+1) = p.2+1 := by
  refine (U.eventually_prod).mpr (.of_forall fun i => ?_)
  filter_upwards [h ((i+1)*k) (by positivity)] with j hj
  obtain ⟨r, e⟩ := hj
  rw [mul_assoc] at e
  dsimp [ratio]
  rw [e, Nat.mul_div_cancel_left _ (by positivity), max_eq_left]
  · exact ⟨dvd_mul_right .., mul_comm ..⟩
  · by_contra! lt
    rw [Nat.lt_one_iff.mp lt, mul_zero] at e
    omega

theorem ratio_pos (p : ℕ × ℕ) : 0 < ratio p :=
  Nat.zero_lt_one.trans_le (le_max_right _ _)

/-- Product clock of Recovery (`n = p.1+1`, `L = p.2+1`, `P = L/n` eventually).
Take for example `UFrame.omega` as outer ultrafilter. -/
def product (h : EventuallyDivisible V) : Clock (ℕ × ℕ) where
  U := U.prod V
  n := ratio
  pos := ratio_pos
  top := tendsto_atTop.2 fun k =>
    (ratio_ok U V h _ (Nat.succ_pos k)).mono fun _ hp =>
      (Nat.le_succ _).trans (Nat.le_of_dvd (ratio_pos _) hp.1)
  dvd k hk := (ratio_ok U V h k hk).mono fun _ hp => hp.1

theorem product_spec :
    ∀ᶠ p in (U.prod V).f, (product U V h).n p * (p.1+1) = p.2+1 :=
  (ratio_ok U V h 1 Nat.zero_lt_one).mono fun _ hp => hp.2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock
