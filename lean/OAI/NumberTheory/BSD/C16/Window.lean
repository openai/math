module

public import OAI.NumberTheory.BSD.WindowPNT
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Algebra.BigOperators.Field

/-! Bridge from theta-mass to log-prime mass by local subdivision. -/

noncomputable section

open Real Filter Topology

namespace OAI.NumberTheory.BSD
namespace C16.Window

theorem empty {a b : ℝ} (h : b ≤ a) : primesOC a b = ∅ := by
  ext p; simp; grind

theorem split {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) (f : Nat.Primes → ℝ) :
    ∑ p ∈ primesOC a c, f p =
    ∑ p ∈ primesOC a b, f p + ∑ p ∈ primesOC b c, f p := by
  rw [show primesOC a c = primesOC a b ∪ primesOC b c by ext; simp; grind, Finset.sum_union]
  rw [Finset.disjoint_left]
  simp only [mem_primesOC]; grind

theorem induction (P : ℝ → ℝ → Prop) (δ : ℝ) (hδ : 0 < δ)
    (small : ∀ a b, a < b → b-a ≤ δ → P a b)
    (join : ∀ a b c, a < b → b < c → P a b → P b c → P a c)
    (a b : ℝ) (h : a < b) : P a b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a with
  | zero => norm_num at hn; cash
  | succ n ih =>
    by_cases e : b-a ≤ δ
    · exact small a b h e
    apply join a (a+δ) b (by cash) (by cash)
    · exact small _ _ (by cash) (by cash)
    · push_cast at hn
      apply ih _ (by cash) (by cash)

variable (f : Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ f p)

def mass (a b X : ℝ) : ℝ :=
  ∑ p ∈ primesOC (X+a) (X+b), f p * primeMass p
def theta (a b X : ℝ) : ℝ :=
  ∑ p ∈ primesOC (X+a) (X+b), f p * (logp p / exp X)

include nn in
theorem sandwich (a b X : ℝ) :
    theta f a b X / exp b ≤ mass f a b X ∧ mass f a b X ≤ theta f a b X / exp a := by
  unfold theta mass
  rw [Finset.sum_div, Finset.sum_div]
  constructor <;> apply Finset.sum_le_sum <;> intro p hp <;> rw [mem_primesOC] at hp <;>
    rw [mul_div_assoc, div_div, primeMass] <;>
    apply mul_le_mul_of_nonneg_left _ (nn _) <;>
    rw [← exp_logp, ← exp_add] <;>
    apply div_le_div_of_nonneg_left (logp_pos _).le (exp_pos _)
  · exact exp_le_exp.mpr hp.2
  · exact exp_le_exp.mpr hp.1.le

variable (c : ℝ) (h : ∀ a b : ℝ,
  Tendsto (theta f a b) atTop (𝓝 (max (exp b - exp a) 0 * c)))

include nn h in
theorem small (ε a b : ℝ) (hab : a < b)
    (hδ : b-a ≤ min 1 (ε/(|c|+1))) :
    ∀ᶠ X in atTop, |mass f a b X - (b-a)*c| < ε*(b-a) := by
  specialize h a b
  rw [max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr hab.le))] at h
  have slack : (b-a)^2*|c| < ε*(b-a) := by cash
  have lo : (b-a)*c - ε*(b-a) < (exp b-exp a)*c / exp b := by
    rw [show _ / exp b = (1-exp (a-b))*c by rw [exp_sub]; field_simp]
    cash [abs_exp_sub_one_sub_id_le (x := a-b) (by cash)]
  have hi : (exp b-exp a)*c / exp a < (b-a)*c + ε*(b-a) := by
    rw [show _ / exp a = (exp (b-a)-1)*c by rw [exp_sub]; field_simp]
    cash [abs_exp_sub_one_sub_id_le (x := b-a) (by cash)]
  filter_upwards [(h.div_const _).eventually (lt_mem_nhds lo),
    (h.div_const _).eventually (gt_mem_nhds hi)] with X hlo hhi
  cash [sandwich f nn a b X]

include nn h in
theorem bound (ε : ℝ) (hε : 0 < ε) (a b : ℝ) (hab : a < b) :
    ∀ᶠ X in atTop, |mass f a b X - (b-a)*c| < ε*(b-a) := by
  refine induction (fun a b => ∀ᶠ X in atTop, |mass f a b X - (b-a)*c| < ε*(b-a))
    _ ?_ (small f nn c h ε) ?_ a b hab
  · positivity
  · intro a b d hab hbd h₁ h₂
    filter_upwards [h₁,h₂] with X h₁ h₂
    unfold mass at *
    rw [split (add_le_add_right hab.le X) (add_le_add_right hbd.le X)]
    cash

end C16.Window

open C16.Window

/-- Given mass limits for theta weighting, deduce mass limits for log-prime mass. -/
public theorem theta_to_mass (f : Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ f p)
    (c : ℝ) (h : ∀ a b : ℝ, Tendsto
      (fun X => ∑ p ∈ primesOC (X+a) (X+b), f p * (logp p / exp X))
      atTop (𝓝 (max (exp b - exp a) 0 * c))) (a b : ℝ) :
    Tendsto (fun X => ∑ p ∈ primesOC (X+a) (X+b), f p * primeMass p)
      atTop (𝓝 (max (b-a) 0 * c)) := by
  rcases le_or_gt b a with e|e
  · simp_rw [max_eq_right (sub_nonpos.mpr e), zero_mul,
      fun X => empty (add_le_add_right e X), Finset.sum_empty]
    exact tendsto_const_nhds
  rw [max_eq_left (sub_nonneg.mpr e.le), Metric.tendsto_nhds]
  intro ε hε
  simpa only [mass, div_mul_cancel₀ ε (sub_ne_zero.mpr e.ne'), Real.dist_eq] using
    bound f nn c h (ε/(b-a)) (div_pos hε (sub_pos.mpr e)) a b e

/-- The basic PNT implies log-prime mass limits on all translates. -/
public theorem WindowPNT.of_basic (h : RankCircuits.PNT.Basic) : WindowPNT := by
  constructor
  intro a b
  suffices H : ∀ u v : ℝ, Tendsto
      (fun X => ∑ p ∈ primesOC (X+u) (X+v), 1 * (logp p / exp X))
      atTop (𝓝 (max (exp v - exp u) 0 * 1)) by
    simpa using theta_to_mass (fun _ => 1) (fun _ => zero_le_one) 1 H a b
  intro u v
  simp_rw [one_mul, mul_one]
  rcases le_total u v with e|e
  · simp_rw [max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr e)), ← Finset.sum_div]
    exact h.tendsto_add_sum e
  · simp_rw [max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr e)),
      fun X => empty (add_le_add_right e X), Finset.sum_empty]
    exact tendsto_const_nhds

end OAI.NumberTheory.BSD
