module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Widths
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Amplification and interpolation budgets for slots
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open Filter Topology

lemma choose_tiny {a : ℝ} (ha : 0 < a) {P : ℝ → Prop}
    (h : ∀ᶠ b in 𝓝[>] (0:ℝ), P b) :
    ∃ (k : ℕ) (b : ℝ), 0 < k ∧ 0 < b ∧ P b ∧ k*b = a := by
  obtain ⟨y, hy, h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨k, hk⟩ := exists_nat_gt (a/y)
  have hk' : (0:ℝ) < k := lt_trans (div_pos ha hy) hk
  have hb : 0 < a/k := by positivity
  refine ⟨k, a/k, by exact_mod_cast hk', hb, h' ⟨hb, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ hk', mul_comm]
    exact (div_lt_iff₀ hy).mp hk
  · rw [mul_div_cancel₀ _ hk'.ne']

lemma Adds.extend {f : ℝ → ℝ} (hf : Adds f) {g a : ℝ} (ha : 0 < a)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (0:ℝ), b*(g-ε) ≤ f b) :
    a*g ≤ f a := by
  have ct : Continuous (fun ε => a*(g-ε)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  rw [← sub_zero g]
  refine le_of_tendsto (ct.continuousAt.mono_left nhdsWithin_le_nhds
    : Tendsto _ (𝓝[>] (0:ℝ)) _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨k, b, hk, hb, h₀, e⟩ := choose_tiny ha (h ε he)
  subst a
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₀ k.cast_nonneg).trans (hf.repeat_block hb hk)

/-- Infer upper bound from Gauss interpolation with n blocks.
d width, fixed edge E and rank cost R. -/
lemma Adds.cap {f : ℝ → ℝ} (hf : Adds f)
    (nonneg : ∀ b, 0 < b → 0 ≤ f b)
    {g d E a : ℝ} (R : ℝ) (hd : 0 < d) (hE : 0 < E) (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → t < d → ∀ᶠ b in 𝓝[>] (0:ℝ),
      ∀ n : ℕ, 0 < n → ∀ x : ℝ, x = n*b+E →
        f x ≤ n*b*(g+t) + (x*d - n*((d-t)*b))*R) :
    f a ≤ a*g := by
  have ct : Continuous (fun t => a*(g+t) + a*t*R) :=
    (continuous_const.mul (continuous_const.add continuous_id)).add
      ((continuous_const.mul continuous_id).mul continuous_const)
  suffices f a ≤ a*(g+0) + a*0*R by simpa
  refine ge_of_tendsto (ct.continuousAt.mono_left nhdsWithin_le_nhds
    : Tendsto _ (𝓝[>] (0:ℝ)) _) ?_
  filter_upwards [Ioo_mem_nhdsGT hd] with t ht
  obtain ⟨k, b, hk, hb, h₀, e⟩ := choose_tiny ha (h t ht.1 ht.2)
  refine slope_compare (err := E*d*R) ?_
  intro N hN
  calc
    N * f a ≤ f (N*a) := hf.repeat_block ha hN
    _ ≤ f (N*a+E) :=
      (le_add_of_nonneg_right (nonneg E hE)).trans
        (hf.plus (by positivity) hE)
    _ ≤ _ := (h₀ (N*k) (by positivity) _ (by rw [Nat.cast_mul, mul_assoc, e])).trans
      (by rw [← e, Nat.cast_mul]; linarith only)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
