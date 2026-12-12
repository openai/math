module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic

/-!
# Normalization

The pointwise price topology at fixed positive width is exactly the
spectrum topology.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

def Point.atWidth {K S : Type} [Field K] (φ : Point K S) (w : ℝ)
    (x : Obj K S) : ℝ :=
  w * Real.logb 2 (φ x)

class WidthScale : Prop where
  of_point {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) ∧
      φ.atWidth w (Raw.label K id (Fin 2)).obj = w

  collapsed {K S : Type} [Field K] [Finite S]
    (p : Rates K S) (h : p.width id ≤ 0) :
    ∀ x, p x = 0

  homeo (K S : Type) [Field K] [Finite S] [Nontrivial S]
    {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x

  rho {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (p : Price K S) :
    IsPoint p.ρ ↔ p.width id = 1

  ordinary {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (h : ¬ NumberField K)
    (φ : Point K S) :
    ∃ p : Price K S, p.width id = 1 ∧ ∀ x, p.ρ x = φ x

  notNF (K : Type) [RCLike K] : ¬ NumberField K

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
