module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Rates

/-!
# Unscored operator prices on finite arrays

These can later be extended to scored and infinite arrays.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
open Tensor Peak
variable {X : Type}

/-- Base prices (before amplification/scoring). We use scored table and wire syntax
to reduce the number of interfaces; note however `wire` does *not* have a score term. -/
structure Plain (x y : X) (p : Tensor.Price X ℚ) (A : Type)
    [Ring A] [Algebra ℚ A] where
  eval : ∀ {I} [Finite I], Table X I → (I → A) → WithBot ℝ
  wire : ∀ {I J F f G g δ R} [Finite I] [Finite J] [Finite R],
    Wire x y (I := I) (J := J) F f G g δ R → eval G g ≤ eval F f
  scalar_eq : ∀ {I} [Finite I] (F : Table X I) (t : I → ℚ),
    eval F (scalar A t) = p.eval F.fmt t
  product : ∀ {I J} [Finite I] [Finite J] (F : Table X I) (G : Table X J) (f : I → A) (t : J → ℚ),
    eval (F.prod G) (times f t) = eval F f + p.eval G.fmt t

end OAI.NumberTheory.Langlands.BlochKato.TP.Lynx
