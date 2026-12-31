module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Pigeon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Gutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-!
# Gates for the echo after endpoint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory PIT Supply Emission DG

namespace Wick
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
variable {I J : Type} {S : Theme I} {U : UFrame I} {V : UFrame J}
variable {y : Ketch.Deck E S U} {f : Face}

variable (y f)
abbrev loft (π : V.Reindex U) :=
  (y.years.pull π).lot V f (y.recs.pull π)
abbrev hollow (π : V.Reindex U) :=
  (y.years.pull π).scene V f (y.recs.pull π)
abbrev stroke (π : V.Reindex U) :
    (hall (world y f)).C ⟶ (hall (hollow y f π)).C :=
  (bareDepot _ .direct).echo y.years π f y.recs

variable {y f}
namespace Bleach
variable (b : Bleach y f) (π : V.Reindex U)
abbrev gulp : (wick y f).graph.Map (loft y f π).grove.graph :=
  b.noon.comp (y.years.reprise π f y.recs).graph

abbrev aperture : (seeds y f).Map (hollow y f π).seed :=
  (b.gulp π).box (.id _)

lemma eq_aperture : b.aperture π =
    b.gate.comp ((y.years.reprise π f y.recs).seeds f.plainHead.eff) :=
  Graph.Map.box_comp b.noon (.id (relief f.plainHead.eff))
    (y.years.reprise π f y.recs).graph (.id _) |>.symm

end Bleach
end Wick

open PIT Supply Place Display Alps DG

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {f : Face}

abbrev horn (x : Atlas F B U V) (f : Face) (c : Cabin) (e) :=
  Wick.hollow (x.finish e) f (c.fstBurst V)
abbrev reed (x : Atlas F B U V) (f : Face) (c : Cabin) (e) :
    (hall (x.west f e)).C ⟶ (hall (x.horn f c e)).C :=
  Wick.stroke (x.finish e) f (c.fstBurst V)


abbrev chime (x : Atlas F B U V) (f : Face) (c : Cabin) (e) :=
  ((x.stay c e).years.stage (x.afield c)).bill f (x.stay c e).recs

namespace Window
variable {e : Bool} (u : Window k f e) (b : Wick.Bleach (x.finish e) f) (c : Cabin)

/-- Horizontal-only widen-replay on echo gate -/
abbrev toll : (x.loft f e).Map (x.chime f c e).grove.graph :=
  b.gulp (c.fstBurst V)

/-- Vertex resulting from chosen sale's seat -/
abbrev payee (i : x.Guest f) := (toll b c).obj (u.pigeon.v i)

abbrev pulse (i : x.Guest f) (t : Idle) : (x.chime f c e).seeds.Obj :=
  (payee u b c i,t)

variable {i j : x.Guest f}

abbrev sound (g : (x.loft f e).edge (u.pigeon.v i) (u.pigeon.v j)) (t) :
    (x.chime f c e).seeds.edge (u.pulse b c i t) (u.pulse b c j t) :=
  .horizontal ((toll b c).map g) _

abbrev tollDen (g : Index i j) (t) := u.sound b c (u.pigeon.den g ()) t
abbrev tollNum (g : Index i j) (t) := u.sound b c (u.pigeon.num g ()) t

end Window
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
