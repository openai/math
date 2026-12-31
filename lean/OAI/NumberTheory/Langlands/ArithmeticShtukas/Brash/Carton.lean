module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Mariner
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Sampan

/-! A literal unit comparison ready for sampling. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open scoped Ac
open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Cache Diagonal Jewel Buoy Mariner

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}
  {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ j, UFrame (H j)}
  {π : (W.bind Z).Reindex L.U} {rs : Table π m}

open Reef

structure Carton (h : Shell g L.years L.U m) {π : (W.bind Z).Reindex L.U}
    (rs : Table π m) where
  a : Aglet L.I
  x : h.h.seed
  l : Gem h a x
  gr : ∀ j, Grown h π rs x j
  ls : ∀ j, Gem (bit h π rs j) (echoMoon (π.piece j) a) ⟨_, gr j⟩

namespace Carton

variable (c : Carton h rs)

abbrev flat := cameo _ c.l
abbrev slice (j : J) := cameo _ (c.ls j)

lemma moon : h.h.Moon c.a := ⟨c.flat.live.usage, c.flat.live.width⟩

lemma washed : Washed π c.a c.x (unitX h.h) :=
  ⟨fun j => ⟨(c.slice j).live.usage, (c.slice j).live.width⟩, c.gr,
    fun j => (unitX (bit h π rs j).h).2⟩

abbrev coin : Coin c.a c.x (unitX h.h) g.σ h.recp g.Ω :=
  ⟨_, c.l.lease⟩

abbrev coins (j : J) : Coin (replay π c.a j) (c.washed.seedAt j) (c.washed.packet j)
    g.σ (rs j) g.Ω :=
  ⟨_, (c.ls j).lease⟩

end Carton
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
