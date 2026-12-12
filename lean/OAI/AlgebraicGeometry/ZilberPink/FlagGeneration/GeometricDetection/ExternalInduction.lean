module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.RingPrograms
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Induction on the standard depth of a ring program
-/

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Nonstandard

/-- Algebraicity criterion for coefficients of bounded cost. -/
def CostCriterion [M : World] [Arith M] : Prop :=
  ∀ {k : ★ℕ} {z : ★ℂ}, Standard k → ☆(ReturnEstimates.Cost k k z) → IsAlgebraic ℚ z

section
variable [M : World] [Arith M]

/-- Induction steps for external predicate. -/
structure Walk (H : ★Hall) (S : ★(Set H.A)) (P : ★(H.A) → Prop) : Prop where
  input (x : ★(H.A)) : ☆(x ∈ S) → P x
  const (a : ★(H.E)) : IsAlgebraic ℚ ☆((a:ℂ)) → P ☆(algebraMap H.E H.A a)
  add (x y) : P x → P y → P ☆(x+y)
  mul (x y) : P x → P y → P ☆(x*y)
  inv (x y : ★(H.A)) : P x → ☆(x*y=1) → P y

end

lemma walk : ∀ᵂ M, CostCriterion → ∀ {H S P}, Walk H S P →
    ∀ {k : ★ℕ}, Standard k → ∀ x : ★(H.A), ☆(x ∈ stage H S k) → P x := by
  eventually M =>
  intro cr H S P w k hk
  refine Standard.induction ?_ ?_ hk
  · intro x hx
    apply w.input
    transfer [hx]
    simpa [stage] using hx
  intro j hj ih x hx
  have disj : ☆(x ∈ stage H S j) ∨
      (∃ a : ★(H.E), ☆(ReturnEstimates.Cost j j (a:ℂ)) ∧ x = (☆(algebraMap H.E H.A a) : ★(H.A))) ∨
      (∃ a : ★(H.A), ☆(a ∈ stage H S j) ∧
        ∃ b : ★(H.A), ☆(b ∈ stage H S j) ∧ x = (☆(a+b) : ★(H.A))) ∨
      (∃ a : ★(H.A), ☆(a ∈ stage H S j) ∧
        ∃ b : ★(H.A), ☆(b ∈ stage H S j) ∧ x = (☆(a*b) : ★(H.A))) ∨
      (∃ a : ★(H.A), ☆(a ∈ stage H S j) ∧ ☆(a*x = 1)) := by
    transfer [hx]
    change x ∈ stage H S j.succ at hx
    rw [stage] at hx
    exact hx
  rcases disj with h | ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,rfl⟩ | ⟨a,ha,b,hb,rfl⟩ | ⟨a,ha,e⟩
  · exact ih _ h
  · apply w.const
    exact cr hj (by transfer [ha]; exact ha)
  · exact w.add _ _ (ih _ ha) (ih _ hb)
  · exact w.mul _ _ (ih _ ha) (ih _ hb)
  · exact w.inv _ _ (ih _ ha) e
