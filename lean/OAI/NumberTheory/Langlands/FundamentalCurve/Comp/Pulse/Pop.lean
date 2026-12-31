module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse

/-! Consequences of split prime abundance. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse
open ArithmeticIntersections Filter

variable {σ τ : Set Nat.Primes} {g : ℝ}

theorem mono (h : Pulse σ g) (m : ∀ᶠ p in cofinite, p ∈ σ → p ∈ τ) : Pulse τ g := by
  obtain ⟨a,k⟩ := ((mem_cofinite.mp m).image logPrime).bddAbove
  intro w t p u
  filter_upwards [h p u,eventually_gt_atTop a] with x b c
  obtain ⟨P,n,o⟩ := b
  refine ⟨P,fun q d => ⟨?_, (n q d).2⟩,o⟩
  by_contra z
  have : logPrime q ≤ a := k ⟨q,fun e => z (e (n q d).1),rfl⟩
  exact not_le.mpr c ((n q d).2.1.trans this)

theorem remove (h : Pulse σ g) (p : Nat.Primes) : Pulse (σ \ {p}) g := by
  apply h.mono
  filter_upwards [eventually_cofinite_ne p] with q ne m
  exact ⟨m,ne⟩

theorem batch (h : Pulse σ g) (k : 0 < g) (M : ℝ) :
    ∃ P : Finset Nat.Primes, ↑P ⊆ σ ∧ M ≤ ∑ q ∈ P, deltaPrime q := by
  let w := (max M 0 + 1) * g
  have p : 0 < w := mul_pos (by positivity) k
  obtain ⟨_,P,m,u⟩ := (h p ((lt_div_iff₀ k).mpr (show M*g < w from
    mul_lt_mul_of_pos_right ((le_max_left ..).trans_lt (by linarith)) k))).exists
  exact ⟨P,fun _ n => (m _ n).1,u⟩

theorem often (h : Pulse σ g) (k : 0 < g) : ∃ᶠ p in cofinite, p ∈ σ := by
  intro n
  have e : Pulse ∅ g := h.mono (n.mono fun _ z m => (z m).elim)
  obtain ⟨P,b,c⟩ := e.batch k 1
  have : P = ∅ := Finset.coe_eq_empty.mp (Set.eq_empty_of_subset_empty b)
  norm_num [this] at c

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse
