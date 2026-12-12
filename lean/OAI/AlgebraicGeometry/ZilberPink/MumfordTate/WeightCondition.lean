module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System


@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable {i : FI}

def WeightCondition (X : AffineSystem i) : Prop :=
  ∀ (s : X.H.Mark) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E →
    ∀ (h : ∀ a, X.H.loc s a ∈ E) (e : TensorExpr) (v : e.idx X.n → ℤ),
      (∀ σ : ℂ ≃ₐ[E] ℂ,
        (e.eval (X.V.tr s s (X.H.via σ.toAlgHom.toRingHom
          (fun a => σ.commutes ⟨_, h a⟩)))).val *ᵥ (Int.cast ∘ v) = Int.cast ∘ v) →
      (Int.cast ∘ v) ∈ ((pan X.V e).fiber s).W 0

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
