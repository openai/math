module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BalanceProof.Balance

/-!
# Balancing profiles, clearing denominators and additive approximation
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open Filter
namespace Count
variable {σ : Scale} {F : Level} {p q : Pole}

theorem balance_spec (hp : p.Valid F) (hw : p.width = 0) : Balance p F (balance F p) := by
  exact BalanceProof.balance_spec hp hw

theorem Balance.scalarBound (σ : Scale) {a : ℕ → Qbar} (h : Balance p F a) :
    ScalarBound σ F p (fun n => a (σ.k n)) := by
  exact BalanceProof.scalarBound σ h

theorem Balance.scalarBound_inv (σ : Scale) {a : ℕ → Qbar} (h : Balance p F a) :
    ScalarBound σ F (-p) (fun n => (a (σ.k n))⁻¹) := by
  exact BalanceProof.scalarBound_inv σ h

theorem Balance.integral {a : ℕ → Qbar} (h : Balance p F a)
    {w : ℝ} (hp : p ≤ w • Pole.H) (k) : IsIntegral ℤ (a k) := by
  exact BalanceProof.integral h hp k

variable {I : ℕ → Type} {x : ∀ n, I n → Qbar}

theorem Bound.eventually_zero (hx : Bound σ F p x) (hp : p.Valid F) (h : p.width < 0) :
    ∀ᶠ n in σ.f, x n = 0 := by
  exact BalanceProof.eventually_zero hx hp h

theorem Bound.clear_small {w : ℝ} (hx : Bound σ F (w • Pole.H) x) :
    ∃ d : ℕ → ℕ, (∀ n, 0 < d n) ∧ Slow σ d ∧
      ScalarBound σ F 0 (fun n => d n) ∧ ScalarBound σ F 0 (fun n => (d n : Qbar)⁻¹) ∧
      ∀ᶠ n in σ.f, ∀ i, IsIntegral ℤ ((d n : Qbar) * x n i) := by
  exact BalanceProof.clear_small hx

/-- Fixed large denominator depending only on p for clearance on its positive
finite part, plus the small correction depending on the list (combined). -/
theorem Bound.clear_large (hx : Bound σ F p x) (hp : p.Valid F) :
    ∃ (w : ℝ) (d : ℕ → ℕ), (∀ n, 0 < d n) ∧
      ScalarBound σ F (w • Pole.H) (fun n => d n) ∧
      Bound σ F (w • Pole.H) (fun n i => (d n : Qbar) * x n i) ∧
      ∀ᶠ n in σ.f, ∀ i, IsIntegral ℤ ((d n : Qbar) * x n i) := by
  exact BalanceProof.clear_large hx hp

theorem Bound.split_sup (hx : Bound σ F (p ⊔ q) x) (hp : p.Valid F) (hq : q.Valid F)
    (h : 0 ≤ (p ⊓ q).width) :
    ∃ y z, Bound σ F p y ∧ Bound σ F q z ∧ y + z = x := by
  exact BalanceProof.split_sup hx hp hq h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
