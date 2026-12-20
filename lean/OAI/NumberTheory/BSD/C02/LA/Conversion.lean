module
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Basic
public import OAI.NumberTheory.RankCircuits.ScoreSector.Sum
public import OAI.NumberTheory.HeckeWeil.T.Generator

/-!
# Price conversion

Interface for using the two earlier price formalisms together. We will
restrict a finite-place or cold price from its possibly non-Euclidean
site geometry to a Euclidean slice and change units.

`Conversion P Q s f` asserts that `P`, on the sites `f x` for Euclidean
`x` and with the required positive scale factor `s`, restricts to `Q`.
The assertion includes consistency for scoring (the underlying
definitions of scored price differ).

`Convert.exists_conversion`: we can do this whenever the scalar
prices and the metric (two-site width) line up.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BSD.C02

open Transcendence.Tensor
open RankCircuits.ScoreSector (embedBot)

section

variable {S E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} {C : HeckeWeil.T.Tariff K}

structure Conversion (P : ExtendedRiemannHypothesis.Price W v) (Q : HeckeWeil.T.Price E C) (s : ℝ) (f : E → S) :
    Prop where
  val {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
    P.val (L.map f) T = ExtendedRiemannHypothesis.scaleBot s (Q.val L T)
  sector {X : Type} [Finite X] {L : Layout E X} {w : X → ℝ}
      (hw : L.IsScore w) (T : X → K) :
    P.sector (L.map f) (fun i => s * w i) T =
      embedBot (ExtendedRiemannHypothesis.scaleBot s (Q.score L.view w T))

end

class Convert : Prop where
  exists_conversion {S E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Field K]
    {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (P : ExtendedRiemannHypothesis.Price W v) (C : HeckeWeil.T.Tariff K) (hultra : ¬C.arch)
    {s : ℝ} (hs : 0 < s) (f : E → S)
    (hscalar : ∀ x, ExtendedRiemannHypothesis.logBot (v x) = ExtendedRiemannHypothesis.scaleBot s (C.scalar x))
    (hd : ∀ x y, P.d (f x) (f y) = s * dist x y) :
    ∃ Q : HeckeWeil.T.Price E C, Conversion P Q s f

end OAI.NumberTheory.BSD.C02
