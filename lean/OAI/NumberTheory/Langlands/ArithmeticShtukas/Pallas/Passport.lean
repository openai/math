module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Flyable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winder.Inspector
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grove.Tree
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under

/-!
# Horizontal passport interface

* Weave, flight, upgrades need no appeal to an arithmetic
  orientation of the *end* of their source. This is key when
  integrating over the active-year actors: static comparisons and
  passage agreement for end visits are enough.
* To that end we need a strong comparison at exposures; namely,
  flying at generic and probing with lag arms gives the *same* bank
  test as visiting with that lag.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections

open LatticeModifications Filter _root_.Topology WireSys Hall Supply Tender

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (W : Pallas g)

abbrev Forest :=
  ∀ (S : Finset Nat.Primes) (s : Stage g.d.N), Fold W.T s.Axis →
    Grove.Tree g W.bg (W.gsys S s)

abbrev rScript := W.bg.script g.setup W.rsys

abbrev gScript (S : Finset Nat.Primes) (s : Stage g.d.N) :=
  W.bg.script g.setup (W.gsys S s)

def winder (S : Finset Nat.Primes) (s : Stage g.d.N) (τ : Fold W.T s.Axis) :
    Winder g W.T.K s (W.gScript S s) W.rScript where
  weave b h := cable _ ((weave (W.lock S) h).drop b)
  flight b h := cable _ ((τ.flight (W.lock S) h).drop b)

variable [VelocityKit.{0}]


structure Passport (trees : W.Forest) : Prop where
  flight {S s} (τ : Fold W.T (Stage.Axis s)) {I J : Type} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {h} :
    g.Flyable S s b h →
    (τ.flight (W.lock S) h).Real b
  probe {S s} (τ : Fold W.T (Stage.Axis s)) {I J : Type} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {k x y} {e : Excursion g W.T.K s I} (hd : e.d.p ∉ g.S₀) :
    e.Exposure S b k x y →
    (W.probe S s τ e.d hd (e.drives b k)).Real b
  arrives {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {D : Deck U}
    {c : County g W.T.K I} {p : c.Port} {x} {d} (hd : Donor.p d ∉ g.S₀)
    (q) {y} {T : J → Terrain (W.scope d hd) y} {Q} :
    p.Arrives d b x T →
    D.Under x.shape →
    Theme.Patch.agenda Q = agendas (actual (W.o d hd) T) →
    (cable g.setup ((W.ferry d hd).drop b)).Passage b D
      ((W.tree.bureau q).patch c.district x) Q
  exposure {S s} (τ : Fold W.T (Stage.Axis s)) {I J : Type} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {k x y} {e : Excursion g W.T.K s I} (hd : e.d.p ∉ g.S₀)
    {D : Deck U} (q) {Q} :
    g.S₀ ⊆ S →
    e.Exposure S b k x y →
    D.Under x.shape →
    Theme.Patch.agenda Q = agendas (actual (W.o e.d hd) (g.lagSites (W.scope _ hd) k y)) →
    (cable g.setup ((W.probe S s τ e.d hd (e.drives b k)).drop b)).Passage b D
      (((trees S s τ).bureau q).patch (g.district s I) x) Q
  inspected {S s} (τ : Fold W.T (Stage.Axis s)) (q) :
    g.S₀ ⊆ S →
    ∃ m : Micron, m.Pullable ∧
      ∃ D, (W.winder S s τ).Inspected S
        ((trees S s τ).bureau q) (W.tree.bureau q) m D
  upgrade {S S' s} (τ : Fold W.T (Stage.Axis s)) {I : Type} {U : UFrame I}
    {D : Deck U} {x} (q) (h : S ⊆ S') :
    g.S₀ ⊆ S →
    g.Variegated s U x →
    D.Under x.shape →
    (cable g.setup (Fuze.drop (fun _ _ => (expand W.T s.Axis h).spec)
      (.id U))).Passage (.id U) D
        (((trees S s τ).bureau q).patch (g.district s I) x)
        (((trees S' s τ).bureau q).patch (g.district s I) x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
