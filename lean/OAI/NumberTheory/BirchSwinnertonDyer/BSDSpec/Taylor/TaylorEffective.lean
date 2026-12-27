module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Taylor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.FP


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Elliptic

/-- Unrestricted computation. Success by searching for output and witness. -/
def Recursive {α β : Type} [FP.Code α] [FP.Code β] (f : α → β) : Prop :=
  ∃ v : (α × β) × ℕ → Prop, FP.F v ∧ ∀ x y, f x = y ↔ ∃ i, v ((x,y),i)

abbrev Coeffs := ℚ × ℚ × ℚ × ℚ × ℚ

def equation (w : Coeffs) : WeierstrassCurve ℚ :=
  ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2⟩

/-- Two uniform computability conclusions. -/
structure Effective : Prop where
  moments :
    ∃ (demand : ℕ × ℕ × ℕ → ℕ) (eval : (ℕ × ℕ × ℕ) × ℕ × List ℕ → ℚ),
      Recursive demand ∧ Recursive eval ∧
      ∀ (W : WeierstrassCurve ℤ) (P : Page),
        Records (W.baseChange ℚ) P → Minimal (W.baseChange ℚ) →
        ∀ (a j k : ℕ) (c : List ℕ), 0 < a →
          (∀ p : Nat.Primes, p.val ≤ demand (a,j,k) → c[p.val]?.getD 0 = Page.count W p) →
          |(eval ((a,j,k),P.N,c) : ℝ) - P.g a j| ≤ (2^k)⁻¹
  curve :
    ∃ f : Coeffs × ℕ → ℕ × ℕ × ℚ,
      Recursive f ∧
      ∀ (w : Coeffs) (P : Page), Records (equation w) P →
        ∀ k : ℕ,
          (f (w,k)).1 = P.N ∧
          (f (w,k)).2.1 = P.r ∧
          |((f (w,k)).2.2 : ℝ) - P.B| ≤ (2^k)⁻¹

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
