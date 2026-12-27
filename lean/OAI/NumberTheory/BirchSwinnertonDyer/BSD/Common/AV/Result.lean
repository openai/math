module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Bore.Consequence

/-!
# No eigenlines for abelian varieties over ℚ
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

open Filter

theorem no_eigen_Vp (A : AV ℚ) (p : Nat.Primes) (x : A.Vp p)
    (h : ∀ σ, ∃ a : ℚ_[p], A.ρV p σ x = a • x) : x = 0 := by
  obtain ⟨N,hn,u⟩ := Bore.uniform A; exact Bore.no p u hn x h

theorem eventually_no_eigen_mod (A : AV ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ x : A.pts (AlgebraicClosure ℚ),
      p.val • x = 0 → (∀ σ : GalAbs ℚ, ∃ a : ℕ, σ • x = a • x) → x = 0 := by
  obtain ⟨N,hn,u⟩ := Bore.uniform A; exact Bore.eventually_no u hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
