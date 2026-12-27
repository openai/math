module

public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
## Triangularity of jets
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FiberJets

noncomputable section

open Module PowerSeries

variable {k : Type*} [Field k]

def jet (k : Type*) [Field k] (n : ℕ) : k⟦X⟧ →ₗ[k] (Fin n → k) :=
  LinearMap.pi (fun i ↦ coeff i.val)

lemma jet_eq_zero {n : ℕ} {s : k⟦X⟧} :
    jet k n s = 0 ↔ n ≤ s.order := by
  constructor
  · intro h; exact nat_le_order _ _ (fun i hi ↦ congrFun h ⟨i, hi⟩)
  · intro h; funext i
    exact coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast i.isLt) h)

section

variable {M : Type*} [AddCommMonoid M] [Module k M] (p : M →ₗ[k] k⟦X⟧)

/-- Triangularity. -/
private lemma approx_coeff (target : ℕ → k) (n : ℕ) :
    ∃ s, ∀ j : ℕ, j < n → (∃ t, (p t).order = j) → coeff j (p s) = target j := by
  induction n with
  | zero => exact ⟨0, fun j h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    by_cases h : ∃ t, (p t).order = n
    · obtain ⟨t, ht⟩ := h
      rw [order_eq_nat] at ht
      refine ⟨s + ((target n - coeff n (p s)) / coeff n (p t)) • t, ?_⟩
      intro j hj hj'
      rw [map_add, map_smul, map_add, map_smul, smul_eq_mul]
      obtain hj | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
      · rw [ht.2 j hj, mul_zero, add_zero, hs j hj hj']
      · rw [div_mul_cancel₀ _ ht.1, add_sub_cancel]
    · refine ⟨s, fun j hj hj' ↦ ?_⟩
      obtain hj | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)
      · exact hs j hj hj'
      · exact absurd hj' h

lemma many_orders [Module.Finite k M] (S : Finset ℕ) (h : ∀ j ∈ S, ∃ t, (p t).order = j) :
    S.card ≤ finrank k M := by
  let q : M →ₗ[k] (S → k) := LinearMap.pi fun i ↦ (coeff i.val).comp p
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨s, hs⟩ := approx_coeff p (fun j ↦ if hj : j ∈ S then z ⟨j,hj⟩ else 0) (S.sup id + 1)
    refine ⟨s, funext fun i ↦ ?_⟩
    exact (hs i (Nat.lt_succ_of_le (Finset.le_sup (f := id) i.prop)) (h i i.prop)).trans
      (_root_.dite_eq_left i.prop)
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_surjective hq

end

section
variable {M : Type*} [AddCommGroup M] [Module k M] (p : M →ₗ[k] k⟦X⟧)

lemma bounded_orders (S : Finset ℕ) (h : ∀ t, t ≠ 0 → ∃ j ∈ S, (p t).order = j) :
    finrank k M ≤ S.card := by
  let q : M →ₗ[k] (S → k) := LinearMap.pi fun i ↦ (coeff i.val).comp p
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero q]
    intro s hs
    by_contra hs'
    obtain ⟨j, hj, hj'⟩ := h s hs'
    exact (order_eq_nat.mp hj').1 (congrFun hs ⟨j,hj⟩)
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hq

end

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FiberJets
