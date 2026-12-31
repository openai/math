module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll.Movement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Poll.Current
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection

/-!
# Contact authorization at all era rooms

Use the full scope of Tempest ferries, thus also long excursions
from G (we will be able to issue even the south credentials) and
thin voyages. Require sample compatibility at VV.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes} {s : Stage g.d.N}


namespace Pact

variable (P : Pact W S s) (b : Spark g)

open Diagonal
variable {Q : WireSys W.bg.N.op} {σ : SpoolData W.bg.N.op}
  (d : Harbor W.M (W.gsys S s).op Q σ)


open Cuisine.Tide

abbrev v {I : Type} (U : UFrame I) (w : I → SpanWidth) :=
  P.issue U d.vert w

structure Floats : Prop extends P.toGear.Ready b where
  current {I : Type} (U : UFrame I) {x : Craft W S s} (hx : d.Crew x) (u : I → x.View) :
    (P.issue U x u).Current b P.t (x.buttons W.shop u)
  rising {I : Type} (U : UFrame I) {x : Craft W S s} (hx : d.Crew x) (u : I → x.View) :
    (P.issue U x u).Rising b P.t
  rolls {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
    {x y : Craft W S s} {u : I → x.View} {w : J → y.View}
    (hx : d.Crew x) (hy : d.Crew y) (f : Ferry x u y w r) (ok : f.OK) :
    (P.issue U x u).Rolls (P.issue V y w) b P.t (f.shift W.shop)
  splits {I J : Type} {U : UFrame I} {V : UFrame J}
    {N : J → Type} {A : ∀ j, UFrame (N j)} (π : (V.bind A).Reindex U)
    (w : I → SpanWidth) :
    (P.v d U w).Splits b P.t π (fun j => P.v d (A j) (w ∘ slice π j))

end Pact
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
