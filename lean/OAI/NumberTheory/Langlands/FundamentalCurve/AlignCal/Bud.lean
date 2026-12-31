module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Roots.RootTrace
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Tally
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatchRecord.Strong
public import OAI.NumberTheory.Langlands.FlagScore

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac

open Var Gap MatchRecord

/-!
Internal A-target: the preselected flag and all data needed
to start the B pass.
-/

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}
variable {I σ : Type}

abbrev Seat (I : Type) := I × Fin 2
abbrev Keys (I : Type) := Seat I ⊕ Seat I

/-- The active right positions do not depend on sector. -/
def Wing (m : Match I σ) (r : Finset I) : Prop :=
  ∀ s i, i ∈ m.A ↔ m.p s i ∈ r

def Voucher {w : Ctx Noise} {X : σ → C} (m : Match I σ)
    (r : Roots S w X) (ε : ℝ) : Prop :=
  ∃ tag : w.pos → Keys I, Function.Injective tag ∧
    ∀ s, ∃ u v : Seat I → ℝ, (∀ j, |u j| ≤ ε) ∧ (∀ j, |v j - 1| ≤ ε) ∧
      ∀ z : Keys I → ℝ,
        Pivot.invoice M (r.mat s) (z ∘ tag) =
          ∑ i ∈ m.A, ∑ d : Fin 2,
            let x := z (.inl (i,d))
            let y := z (.inr (m.p s i,d))
            u (i,d) * (x^2 - y^2) + v (i,d) * x * y

variable [Measured C] [LengthComplete C]

/-- Arbitrarily large strong matches paying for A-wire with small deficit. -/
def Buds (S : Stage M N C) : Prop :=
  ∃ H ≥ 1, ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ n₀ : ℕ,
    ∃ n ≥ n₀, ∃ (I σ : Type) (_ : Fintype I) (_ : Nonempty I) (_ : DecidableEq I)
      (_ : Fintype σ) (m : Match I σ) (R : Finset I)
      (X : σ → C) (w : Ctx Noise) (_ : Nonempty w.pos)
      (r : Roots S w X) (l : ℕ) (D : FlagChain (Sb (bipro X)) l) (s : Fin l → ℝ),
      Wing m R ∧ r.Valid ∧ Voucher m r ε ∧ Antitone s ∧ Strong m (D.score s) n H ∧
        (∀ i, r.Regular (D.cut i)) ∧
        -(η * √(Fintype.card I)) * len C (bipro X) ≤ tally s (r.trace ∘ D.cut)

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
