module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Patron
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Broadcast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Hoist

/-!
# Unit vertex signals for D and EP
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory DG Emission

structure Pigeon (G H : Graph) where
  v : G.Obj → H.Obj
  paths {a b} : G.edge a b → Type
  mail {a b} (e : G.edge a b) : Nonempty (paths e)
  den {a b} (e : G.edge a b) : paths e → H.edge (v a) (v a)
  num {a b} (e : G.edge a b) : paths e → H.edge (v a) (v b)

namespace Pigeon
variable {G H : Graph} (p : Pigeon G H) (J : Graph)

def walks {a b} : (G.box J).edge a b → Type
  | .vertical .. => Unit
  | .horizontal e _ => p.paths e

def box : Signal (G.box J) (H.box J) where
  v i := (p.v i.1, i.2)
  paths := p.walks J
  den
    | .vertical .., _ => none
    | .horizontal e _, q => some (.horizontal (p.den e q) _)
  num
    | .vertical _ f, _ => .vertical _ f
    | .horizontal e _, q => .horizontal (p.num e q) _

lemma full : (p.box J).Full := by
  intro _ _ g
  cases g with
  | vertical => exact ⟨()⟩
  | horizontal e _ => exact p.mail e

end Pigeon

open PIT Supply Place Display Alps DG

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {z : Cache k n T} {f : Face} {c : Cabin} {e : Bool}

abbrev mapKey (f : Face) := relief f.plainHead.eff
abbrev den (x : Atlas F B U V) (f) := (Wick.wick x.old f).graph
abbrev loft (x : Atlas F B U V) (f) (e) := (Wick.wick (x.finish e) f).graph

namespace Cache.Patron
variable [Horizon] (m : z.Patron f)

def pigeon (c : Cabin) : Pigeon (x.den f) (z.grove f c).graph where
  v := m.vertex c
  paths g := {p // m.accepts (c := c) g p}
  mail g := by obtain ⟨p,h⟩ := m.sells c g; exact ⟨p,h⟩
  den _ p := m.peg p.property
  num _ p := m.num p.property

abbrev signal (c : Cabin) := (m.pigeon c).box (mapKey f)

end Cache.Patron

open Cache
structure Window (k : x.Voyages) (f) (e) where
  rack : Ketch.Shifted (x.old.lot f) x.b.base ((x.finish e).lot f)
  sale {a b : x.Guest f} (g : Index a b) : {s : SaleA e a b // buys (k := k) g s}

namespace Window
variable (w : Window k f e)

def pigeon : Pigeon (x.den f) (x.loft f e) where
  v := onward w.rack
  paths _ := Unit
  mail _ := ⟨()⟩
  den g _ := peg w.rack (w.sale g).val
  num g _ := num w.rack (w.sale g).val

abbrev signal := w.pigeon.box (mapKey f)

end Window

abbrev east (x : Atlas F B U V) (f) := Wick.world x.old f
abbrev west (x : Atlas F B U V) (f) (e) := Wick.world (x.finish e) f
abbrev trip (x : Atlas F B U V) (f) (e) := (hall (x.east f)).C ⟶ (hall (x.west f e)).C

variable {g : x.trip f e}

abbrev window (μ : Ketch.Wears ((k e).manifest f) ((x.old.key .direct f).post g.h)
    ((x.finish e).key .direct f)) : Window k f e where
  rack := μ.shift
  sale {a b} s :=
    let n := μ.sale (Wick.vertex _ _ a) (Wick.vertex _ _ b) s
    ⟨n.choose, n.choose_spec.1⟩

def portage (μ : Ketch.Wears ((k e).manifest f) ((x.old.key .direct f).post g.h)
    ((x.finish e).key .direct f)) :
    (window μ).signal.Carry
      ((Wick.key x.old f .direct).post g.h)
      (Wick.key (x.finish e) f .direct) where
  iso i := μ.iso (Wick.vertex _ _ i.1) i.2
  isIso
    | .vertical .., _ => IsIso.id _
    | @Graph.BoxEdge.horizontal _ _ a b s d, _ =>
      ((μ.sale (Wick.vertex _ _ a) (Wick.vertex _ _ b) s).choose_spec.2 d).1
  commute
    | .vertical a e, _ => μ.vertical (Wick.vertex _ _ a) e
    | @Graph.BoxEdge.horizontal _ _ a b s d, _ =>
      ((μ.sale (Wick.vertex _ _ a) (Wick.vertex _ _ b) s).choose_spec.2 d).2

lemma broadcast (src : Tested (x.east f)) (dst : Tested (x.west f e))
    (h : (k e).Hoist .direct f g)
    (w : Wick.Bleaches (x.finish e) f .direct) :
    ∃ (b : Window k f e) (a : Wick.Bleach (x.finish e) f),
      Broadcast (x.gate f) a.gate b.signal g := by
  obtain ⟨a,⟨s⟩⟩ := w
  obtain ⟨μ⟩ := h.floats.wears
  exact ⟨_, a, (UnitPrice.iff_passport src dst).mpr h.passport, ⟨(portage μ).right s.symm⟩⟩

end Atlas

section
open Lab Probe
variable {ι : Type} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι} {G H : Graph}
variable {S T U : Scene L} {i : G.Map S.seed} {j : H.Map T.seed} {k : H.Map U.seed}
variable {s : Signal G H}
  {F : (hall S).C ⟶ (hall T).C} {E : (hall T).C ⟶ (hall U).C}

lemma Broadcast.post (h : Broadcast i j s F) (u : UnitPrice E)
    (e : (tag T j).post E.h ≅ tag U k) :
    Broadcast i k s (F ≫ E) :=
  ⟨h.shows.comp u,⟨((h.onGen.some.post _).right e.symm).left
    ((tag S i).postIso (DMap.hComp F E))⟩⟩

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
