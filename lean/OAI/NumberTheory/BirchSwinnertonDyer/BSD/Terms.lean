module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Well
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Budget.Loose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Price.ArchPrice


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Log.Budget

variable {α : Type}

/-- Relative parameter stays bounded. -/
def Snug (b : Budget α) : Prop := Bound.Poly 0 b.v

end BSD.Log.Budget

namespace BSD.P5.Windfall
open Log P2 P3.Vol _root_.CategoryTheory CategoryTheory
variable {α : Type} (R : Realization)

/-- Sharp prices on snug windows. -/
def Highlight {C : Type*} [Category* C] [Preadditive C] [Price C] (b : Budget α)
    {X Y : α → C} (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃β : Type⦄ (q : β → α), (b.comp q).Snug → SubQ (b.comp q).u (fun j => f (q j))

/-- The test on entries. `fund` will be a plot with this tame predicate. -/
structure Terms (cash : Bool) (b : Budget α) (x : α → Metal R) : Prop where
  ordinary : Ordinary b.u (fun i => (R.W.actArch (ore R (x i))).coeHom)
  highlight : Highlight b (fun i => (R.W.actArch (ore R (x i))).coeHom)
  denom : cash → Lat.DenomTame b.u (fun i => (R.W.act (ore R (x i))).coeHom)

instance : Price (Raw (Metal R)) :=
  Price.pull (Raw.baseChange (ore R))

structure Trust (cash : Bool) where
  L : Plot (Metal R)
  tame : ∀ {α : Type} {b : Budget α} {x}, L.Tame b x ↔ Terms R cash b x
  points : L.HasPoints
  complete : cash → Complete L (tested R)
  accepts {α : Type} {b : Budget α} {x} : R.plot.Tame b x → L.Tame b (fun i => vein R (x i))

end BSD.P5.Windfall

end OAI.NumberTheory.BirchSwinnertonDyer
