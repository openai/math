module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Gateway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Festival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Receipt

/-! # Tyrol closure surface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open Tyrol LatticeModifications
open scoped AG.Concrete Concrete

variable [Zenith]

set_option backward.isDefEq.lazyProjDelta false

def GatewayReady (t : HalfDay) : Prop :=
  ∀ (p : Townhall t.W.toAgora t.c) d hd,
    ∃ c : (t.W.t d hd).DayRights t.W.shop (t.W.scope d hd)
      (fun _ => t.g.slot (t.W.scope d hd)) (t.W.fleet d.p),
      ∀ M, (∀ f : Supply.Face, (∃ j, f.slots = {j}) → Suite c M f) →
        ∀ v, Gateway t.g M (p.tariff d hd v)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
