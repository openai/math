module

import OAI.Analysis.AsymptoticField.Ultrametric

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Contraction in an auxiliary budget

Ordinary Picard iteration on raw fields, where one controls a
supremum norm (restricted domain) via a finer budget, e.g. using
time weights or measuring individual columns separately.
Limits are pointwise; the convergence is uniform on that domain.

Used in the RI driver, RO clearance replay and RO column crossing.
-/

namespace OAI.Analysis

public section
namespace AsymptoticField

open Filter Set Topology

variable {X Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]

/-- Fixing the step `F` within the class `P`.

* `B` controls on-domain sup and is closed under uniform convergence.
* `P` need only be closed for sequences following the iteration,
  within the budget `R`. Also, off-domain conditions are allowed:
  there's a specific choice of "limit" off-domain too.
-/
theorem raw_contraction
    {F : (X → Y) → X → Y} {P : (X → Y) → Prop} {B : (X → Y) → ℝ → Prop}
    {D : Set X} {R C q : ℝ}
    (sub : ∀ ⦃x y r s⦄, B x r → B y s → s ≤ r → B (x - y) r)
    (bound : ∀ ⦃x r⦄, 0 ≤ r → B x r → ∀ p ∈ D, ‖x p‖ ≤ C * r)
    (closed : ∀ ⦃u : ℕ → X → Y⦄ ⦃x r⦄, (∀ n, B (u n) r) →
      TendstoUniformlyOn u x atTop D → B x r)
    (zero : P 0) (step : ∀ ⦃x⦄, P x → P (F x))
    (limit : ∀ ⦃u : ℕ → X → Y⦄, (∀ n, P (u n)) → (∀ n, B (u n) R) →
      (∀ n, u (n + 1) = F (u n)) →
      let x p := limUnder atTop fun n => u n p
      TendstoUniformlyOn u x atTop D → P x)
    (hR : 0 ≤ R) (start : B (F 0) R) (hq : 0 ≤ q) (hq1 : q < 1)
    (shrink : ∀ ⦃x y r⦄, P x → P y → 0 ≤ r → B (x - y) r → B (F x - F y) (r * q)) :
    ∃ x, P x ∧ B x R ∧ EqOn (F x) x D := by
  let u n := F^[n] 0
  have next n : u (n + 1) = F (u n) := Function.iterate_succ_apply' ..
  have good n : P (u n) := by
    induction n with
    | zero => exact zero
    | succ n ih => rw [next]; exact step ih
  have bz : B 0 R := by simpa using sub start start le_rfl
  have stays n : B (u n) R := by
    induction n with
    | zero => exact bz
    | succ n ih =>
      have b := shrink zero (good n) hR (sub bz ih le_rfl)
      rw [next, ← sub_sub_cancel (F 0) (F (u n))]
      exact sub start b (mul_le_of_le_one_right hR hq1.le)

  -- Geometric diameters of tails.
  have nn n := mul_nonneg hR (pow_nonneg hq n)
  have decay : Tendsto (fun n : ℕ => C * (R * q ^ n)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul R).const_mul C
  have tail n : ∀ m ≥ n, B (u m - u n) (R * q ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      exact fun _ _ => sub (stays _) (stays _) le_rfl
    | succ n ih =>
      rintro (m|m) hn
      · exact (Nat.not_succ_le_zero _ hn).elim
      rw [next, next, pow_succ, ← mul_assoc]
      exact shrink (good _) (good _) (nn _) (ih m (Nat.le_of_succ_le_succ hn))

  let x p := limUnder atTop fun n => u n p
  have error p (hp : p ∈ D) :=
    (AsymptoticField.limit_of_le (u := fun n => u n p) decay fun n m hn =>
      bound (nn _) (tail n m hn) p hp).2
  have lim : TendstoUniformlyOn u x atTop D :=
    AsymptoticField.squeeze_uniformlyOn decay fun n p hp => error p hp n
  have px : P x := limit good stays next lim

  -- Hence also F x falls into the same shrinking tails.
  have last n : B (F x - u (n + 1)) (R * q ^ (n + 1)) := by
    rw [next, pow_succ, ← mul_assoc]
    apply shrink px (good _) (nn _)
    refine closed (fun m => tail n (m + n) (Nat.le_add_left ..))
      (AsymptoticField.squeeze_uniformlyOn (decay.comp (tendsto_add_atTop_nat n)) ?_)
    intro m p hp
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
    exact error p hp _

  refine ⟨x, px, closed stays lim, fun p hp =>
    tendsto_nhds_unique ?_ ((lim.tendsto_at hp).comp (tendsto_add_atTop_nat 1))⟩
  exact AsymptoticField.squeeze_norm_sub (decay.comp (tendsto_add_atTop_nat 1)) fun n =>
    bound (nn _) (last n) p hp

end AsymptoticField

end

end OAI.Analysis
