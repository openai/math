module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Flyable
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far

/-!
# Seals for Hanger routes

The full angle credentials for the active routes, not just the
velocity or ERA consequences. Target season: W with the activated
workspace kit, away from the fixed finite set g.S₀.

A flight is *licensed* here when its era angles are Done. This is
not by definition Flyable. In particular the ribbon specializations
also have actual ingress via any donor **after** such a flight.

For exposure credentials: combine `seal.probe d hd (seal.drive ss
ex) far`. Even d can be a different donor than for the exposure,
since we only give active credentials, not passive acceptance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture WireSys Filter Hall

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

/-- Active flight credentials. -/
abbrev Licensed (S : Finset Nat.Primes) (s : Stage g.d.N)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) (h : J → s.Packet → TimeGroup W.T.K) :=
  W.hall.Done (W.gdress S s) b (fun _ => W.rlook) ((W.τ s).flight (W.lock S) h)

structure Seal : Prop where
  visit (d : Donor W.T.K) (hd : d.p ∉ g.S₀) {I J : Type}
    {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w} :
    b.Far w → W.hall.Done W.rdress b (W.visa d ∘ w) (W.ferry d hd)
  weave (S : Finset Nat.Primes) (s : Stage g.d.N) {I J : Type}
    {U : UFrame I} {V : UFrame J} (b : U.Branch V) (h) :
    W.hall.Done (W.gdress S s) b (fun _ => W.glook S s) (weave (W.lock S) h)
  enlarge {S S' : Finset Nat.Primes} (s : Stage g.d.N) (ss : S ⊆ S') {I J : Type}
    {U : UFrame I} {V : UFrame J} (b : U.Branch V) :
    W.hall.Done (W.gdress S s) b (fun _ => W.glook S' s)
      (fun _ _ => (expand W.T s.Axis ss).spec)
  fly {S s} {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {h} :
    g.S₀ ⊆ S → g.Flyable S s b h → W.Licensed S s b h
  drive {S s} {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {e : Excursion g W.T.K s I} {k x y} :
    g.S₀ ⊆ S → e.Exposure S b k x y → W.Licensed S s b (e.drives b k)
  probe (d : Donor W.T.K) (hd : d.p ∉ g.S₀) {S s} {I J K : Type}
    {U : UFrame I} {V : UFrame J} {Z : UFrame K} {b : U.Branch V} {c : V.Branch Z} {h w} :
    W.Licensed S s b h → c.Far w →
    W.hall.Done (W.gdress S s) (b.trans c) (W.visa d ∘ w)
      (W.probe S s (W.τ s) d hd (h ∘ c.base))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
