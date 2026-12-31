module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Static
public import OAI.NumberTheory.Langlands.LatticeModifications.Reprises
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Admits
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop

/-!
# Pay-return predicate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission Lab

variable {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {I : Type} {U : UFrame I}
    {L : Ac.{0}} [Tensor L]
    [Serre.Available.{0}]
    {R : RGov g K L}

abbrev Gov.backdrop (R : RGov g K L) (p : AbsPlan g K) (y : Swatch g) :
    R.script.Request :=
  R.bureau.request p.acre y.shape y.color

abbrev Gov.Seat (R : RGov g K L) (p : AbsPlan g K) (n : ℕ) (y : Swatch g) :=
  R.Salaried p n (y.palette mainU)

abbrev Gov.around (R : RGov g K L) (D : Depot L)
    (p : AbsPlan g K) (A : Face) (y : Swatch g) (i : R.Pad U) :=
  D.accel R.year (R.backdrop p y) A y.shape i

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {k : TFun N L}

/-- An admitted fee, reprising after going around the campaign again. -/
abbrev Gov.Reprise (R : RGov g K L) (h : R.year.Hum k) (m : Seal.Mode)
    (p : AbsPlan g K) (A : Face) (y : Swatch g) (i : R.Pad U) :=
  (R.rail h m A i).Reprises U (R.around (bareDepot L m) p A y i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
