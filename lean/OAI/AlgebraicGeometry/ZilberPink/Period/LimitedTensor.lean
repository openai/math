module

public import OAI.AlgebraicGeometry.ZilberPink.Period.LimitedSize
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSystem
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorSize

/-!
# Limited size through expressions
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

@[expose] def SystemData.tensorSystem (A : SystemData) (e : TensorExpr) : SystemData :=
  ⟨_, A.X.tensorSystem e⟩

abbrev InternalSystem.tensorSystem [M : World] (A : InternalSystem) (e : ★ TensorExpr) : InternalSystem :=
  ☆(A.tensorSystem e)

lemma limitedSize_voice : ∀ᵂ M, ∀ {A : InternalSystem}, LimitedSize A → ☆(A.X.Good) →
    ∀ (e : ★ TensorExpr), Standard ☆(stock e) → LimitedSize (A.tensorSystem e) := by
  eventually M =>
  rintro A ⟨m,hm,h⟩ g e he
  refine ⟨_, (he.mul (hm.add standard_one)).add
    (‡standard_pow (hm.add (standard_ofNat 2)) he), ?_⟩
  transfer [h, g]
  exact h.tensorSystem g e

end OAI.AlgebraicGeometry.ZilberPink.Period
