module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Lit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Echo

/-!
# Year activation and air in an era

Lower year credential at the era, corresponding to some of the
conditions on Cumulus independently of contacts or sunlit fluidity.
Unpins contact-crossing eligibility through literal playback.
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


variable (b : Spark g)

open Diagonal
variable {Q : WireSys W.bg.N.op} {σ : SpoolData W.bg.N.op}
  (d : Harbor W.M (W.gsys S s).op Q σ)


structure Moorage : Prop where
  ready : d.Ready
  lit {I : Type} (U : UFrame I) {x : Craft W S s} : d.Crew x → ∀ u : I → x.View,
    Lit b (W.G S s) U (x.buttons W.shop u)
  ignites {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
    {x y : Craft W S s} {u : I → x.View} {w : J → y.View}
    (hx : d.Crew x) (hy : d.Crew y) (f : Ferry x u y w r) (ok : f.OK) :
    (f.shift W.shop).Ignited (x.buttons W.shop u) (y.buttons W.shop w)
  goes {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
    {x y : Craft W S s} {u : I → x.View} {w : J → y.View}
    (hx : d.Crew x) (hy : d.Crew y) (f : Ferry x u y w r) (ok : f.OK) :
    (f.shift W.shop).Goes (patch b (W.G S s)) (patch b (W.G S s)) b.union (fun _ => 1)


variable {b d}

lemma Moorage.air (h : Moorage b d)
    {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
    {x y : Craft W S s} {u : I → x.View} {w : J → y.View}
    (hx : d.Crew x) (hy : d.Crew y) (f : Ferry x u y w r) (ok : f.OK)
    {e : Deck U} {m} (hm : Here b (W.G S s) e m)
    {a : Face} (v : Visible b a) :
    (f.shift W.shop).Air (x.buttons W.shop u) (y.buttons W.shop w)
      (sequence g) a m (fun j => m (r.base j)) 1 :=
  Here.air (h.lit U hx u) hm (h.lit V hy w)
    (h.ignites hx hy f ok) (h.goes hx hy f ok)
    (echoLink f W.shop _) v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
