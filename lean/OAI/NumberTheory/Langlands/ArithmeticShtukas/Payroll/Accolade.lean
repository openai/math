module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Stockroom
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bidden
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swatch.Beam.Chroma
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wide
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loop.LoopTrack

/-!
# Accolades of payroll exercises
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

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  {m : Seal.Mode} {Ξ : Galaxy g K}

open Swatch.Beam

/-- Wage criteria at stationary swatches and regular price rays.
No simultaneity condition between wide-exercise choices needed here. -/
structure Payroll.Accolade (o : Payroll (bareDepot L m) R Ξ)
    (κ : TFun N L) : Prop where
  hum : R.year.Hum κ
  rings {v n i j} {x y : Swatch g} :
    R.Exercise v n (x.palette mainU) (y.palette mainU) i j →
    Loop.Ringing mainU R.year R.buttons g.dimensions
      (R.backdrop v.plain y) x.shape y.shape
  reprise {v n i j} {x y : Swatch g} :
    R.Exercise v n (x.palette mainU) (y.palette mainU) i j →
    ∀ c d hd A, A ∈ Ξ.invited v d hd →
      R.Reprise hum m v.plain x.shape y i
        (o.wide v c (x.palette mainU) (y.palette mainU) i j d hd A)
  funds {v n i j} {x y : Swatch g} :
    R.Exercise v n (x.palette mainU) (y.palette mainU) i j →
    ∀ {b : Spark g} (_ : b.swatch ≤ x) (r : Swatch.Beam b x)
      {ht size}, 0 < ht → 0 < size → ∀ {c d hd A k},
      (∀ z, R.Seat v.plain b.slot b.swatch z →
        (R.hub (bareDepot L m) b.face z).Funds ((unit b).rate ht size) k
          (o.pay v c (b.palette mainU) z d hd A)) →
      (R.hub (bareDepot L m) x.shape i).Funds (r.rate ht size) k
        (o.wide v c (x.palette mainU) (y.palette mainU) i j d hd A)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
