module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-! # The concrete chart classes are saturated -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

private lemma sat (P : MorProp ℤ) [CompStable P] [BaseStable P]
    (cancel : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, P g → P (f ≫ g) → P f)
    {X Y} {f : X ⟶ Y} (h : ChartSat (@P) f) : P f :=
  h {
    Chart := P
    id := CompStable.id
    comp := CompStable.comp
    cancel := cancel
    base_change := fun sq hp => BaseStable.base hp sq.flip
    Probe := GeoFld
    space := fun F => spec F
  } (fun _ hf => hf)

public theorem concrete : Concrete where
  zar := sat OpenImm (fun h u => by have := h.mono; exact OpenImm.of_comp u)
  et := sat Etale (fun h u => u.etale_cancel h)
  proper := sat Proper (fun h u => Proper.of_comp u h.separated)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
