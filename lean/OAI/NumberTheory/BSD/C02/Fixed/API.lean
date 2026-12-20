module

public import OAI.NumberTheory.BSD.C02.Fixed.Base
public import OAI.NumberTheory.BSD.C02.Fixed.Plate
public import OAI.NumberTheory.BSD.C02.Fixed.Solo

/-!
# The store interface

A choice of the schedule and contact inputs, guaranteeing separation after
prices are set.
-/

@[expose] public section

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

structure Store.Sound {s : Sep.Schedule} (z : Store s) {b : Bench} {run : Run b}
    (shoe : Shoe run z.cat) : Prop where
  common_len : shoe.LenBase
  vol (ω : shoe.mesh.Ω) :
    ∃ p off, z.Plate p off (fun R {_} x => len (shoe.pt R x ω))

theorem Store.nonemptyTime : Nonempty Time := ⟨⟨1,1⟩⟩
attribute [local instance] Store.nonemptyTime

class StoreAPI : Prop where
  exists_store :
    ∃ (s : Sep.Schedule) (z : Store s), ∀ {b : Bench} {run : Run b} (shoe : Shoe run z.cat),
      z.Sound shoe → Fixed.Proposal s shoe.mesh shoe.web shoe.common

end OAI.NumberTheory.BSD.C02
