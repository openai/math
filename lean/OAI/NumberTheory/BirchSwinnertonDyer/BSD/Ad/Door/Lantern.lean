module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tip.Mark
public import Mathlib.NumberTheory.Padics.PadicIntegers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Realizable

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open BSD.Common.TruncPath

/-- Arithmetic realizability of monodromy and two fiber Galois actions.
Interface hiding étale fundamental group import (see `Accessor.lean`). Via
accessor: there exists a continuous representation of Track into matrices on ι
over ℤ₂ inducing these three actions. -/
public def Lantern (L : Latch) (t : Tip L.U) (a : Arc t.base L.one)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Loop t.base →* Matrix ι ι ℤ)
    (gal auxGal : L.G →* Matrix ι ι ℤ_[2]) : Prop := by
  exact Realizable L t a M gal auxGal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
