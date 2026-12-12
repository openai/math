module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Tensor
public import Mathlib.Analysis.Complex.Basic

/-!
# Orbit dimension input to jet rank
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open Matrix
open OAI.NumberTheory.Transcendence Groups

/-- The entropy input. In applications one takes `h` the infinitesimal rank. -/
def OpenOrbit {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (GL n ℂ)) (e : TensorExpr) (v : e.idx n → ℂ) (h : ℕ) : Prop :=
  ∃ π : Fin h ↪ e.idx n,
    (interior (Set.range fun g : G ↦ ((e.eval g).val *ᵥ v) ∘ π)).Nonempty

end OAI.AlgebraicGeometry.ZilberPink.Jet
