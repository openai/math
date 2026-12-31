module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.Tensor.Price
public import OAI.NumberTheory.Langlands.Tensor.Soft
public import Mathlib.Data.Fintype.Prod

/-!
# The length-price inequality

Interface on the way to pricing operator arrays. Needed especially
to glue arithmetic coupons to the Gaussian price.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor

abbrev tie {X I U V : Type} (x y : X) (F : Format X I) : Format X (I × U × V) :=
  F.prod ((Format.single x).prod (.single y))

/-- Activation: scalar price vs. arithmetic rank, at width w.
(Think x output endpoint, y input; U,V legs there.) -/
def Full (C : Ac.{0}) [QLinear C] [Abel C] [Measured C]
    {X : Type} (p : Price X ℚ) (x y : X) (w : ℝ) : Prop :=
  ∀ {I U V : Type} [Finite I] [Fintype U] [Fintype V]
    (F : Format X I) (t : I → ℚ) (r : I × U × V → ℚ)
    {Z : C} (b : U → Mor Z Z) (a : V → Mor Z Z) (g f : Mor Z Z),
    (∀ i, t i • f = ∑ u, ∑ v, r (i,u,v) • (b u * g * a v)) →
    p.eval F t + w * wlog ((len C).rk f) ≤
      p.eval (tie x y F) r + w * wlog ((len C).rk g)

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
