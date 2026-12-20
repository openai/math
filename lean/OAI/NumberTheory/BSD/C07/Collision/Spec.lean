module

public import OAI.NumberTheory.BSD.C07.Collision.Cross
public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.BSD.LogPrime
public import OAI.NumberTheory.BSD.C08.Diag.Cost

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

open MeasureTheory
open scoped Quaternion

def Cost.Collision {G : PhaseGroup} (C : Cost G) (tr : Nat.Primes → ℝ) : Prop :=
  ∃ S ∈ (Filter.cofinite : Filter Nat.Primes), ∃ μ : Nat.Primes → Measure G,
    (∀ p, IsProbabilityMeasure (μ p)) ∧
    (∀ p ∈ S, ∀ᵐ (h : G) ∂μ p, 2 * Real.sqrt p.val * (h : ℍ).re = tr p) ∧
    ∀ P Q, C.Regular P → C.Regular Q → (∀ z, P z * Q z = 0) →
      (∃ I : Band, ∀ z, Q z ≠ 0 → z.t ∈ I.Ioo) →
    ∀ w, (P ⊔ Q).mass < w →
    ∀ s : Finset Nat.Primes, (s : Set Nat.Primes) ⊆ S →
      C.h (P ⊔ Q) w +
        ∑ p ∈ s, logp p * ∑ j ∈ ({1,2} : Finset ℕ),
          (∫ h, P.corr Q ((Z.mk (logp p) h)^j) ∂μ p)
        ≤ C.h P w + w * Q.comass + C.price Q + (Q * Q).comass

end OAI.NumberTheory.BSD
