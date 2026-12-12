module

public import OAI.AlgebraicGeometry.ZilberPink.Optimal
public import OAI.AlgebraicGeometry.ZilberPink.Degree
public import OAI.AlgebraicGeometry.ZilberPink.Codes

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG
open OAI.NumberTheory.Transcendence.Analytic

variable {S : Type} [Var S] (special : Set S → Prop)
variable {n : ℕ} (j : S → CP (Fin n))

/-- Effective bound on σ at the fixed embedding, spelling out both finiteness
of Opt and the degree-sum bound. -/
def RecursiveBound : Prop :=
  ∃ F : ℕ → ℕ, Computable F ∧
    ∀ (d : ℕ) (Y : Set S), ZI Y → ZLC Y → projDegree (j '' Y) ≤ d →
      ∃ opt : Finset (Set S),
        (∀ Z, Z ∈ opt ↔ Optimal special Y Z) ∧
        ∑ Z ∈ opt, projDegree (j '' Z) ≤ F d

/-- Listing theorem conclusion at the fixed embedding. -/
def Algorithm : Prop :=
  ∃ f : FormulaCode → ListCode, Computable f ∧
    ∀ (p : FormulaCode),
      let X := j ⁻¹' p.projective n
      let output := (f p).projective n
      ZLC X →
      output.Nodup ∧
      ∀ t, t ∈ output ↔
        ∃ Z, Optimal special X Z ∧
          t = (j '' Z, defect special Z, j '' (specialClosure special Z))

end OAI.AlgebraicGeometry.ZilberPink
