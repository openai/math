module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.BasicCover

/-!
Ring-theoretic probe for ambient recovery. See ProbeBuild.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Opposite

variable {k : Type} [Field k]

/-- A point whose Zariski neighbourhoods are all the whole space. -/
def Minimal (S : Aff k) : Prop :=
  ∃ e : S.unop →ₐ[k] k, ∀ x, e x ≠ 0 → IsUnit x

/-- Equation-lifting for the second type of basic cover. -/
def Retracts (S : Aff k) : Prop :=
  ∀ (T : Aff k) (f : T ⟶ S), PositiveFree f → ∃ g, g ≫ f = 𝟙 _

/-- The infinitesimal-line probe construction for ambient reconstruction. -/
def Probe (k : Type) [Field k] : Prop :=
  ∃ Q P : Aff k, Minimal Q ∧ Retracts Q ∧ Minimal P ∧
    ∃ f g : Q.unop →ₐ[k] P.unop, f ≠ g ∧
      ∀ x y, (g x - f x) * (g y - f y) = 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
