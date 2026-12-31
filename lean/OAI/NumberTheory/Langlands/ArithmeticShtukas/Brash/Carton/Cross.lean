module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Carton
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Zip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Bight

/-! Through pilot cord drives: clip edges read literally by the river. -/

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

namespace Carton

variable (c : Carton h rs) (e : RiverY (t := g.t) π h.h)

abbrev baggage : Bight π :=
  ⟨c.flat.wire, fun j => (c.slice j).wire.2⟩

abbrev brace (A : Bight π) : (L.years.clips π g.t.fy m).Clip :=
  ⟨c.a.bed A.spool.1, ⟨c.moon.usage, c.moon.width, A.spool.2⟩, fun _ => c.a.width,
    .of_forall fun j => ⟨(c.slice j).live.usage, (c.slice j).live.width, A.bound j⟩⟩

lemma tie (A : Bight π) (j : J) :
    ((L.years.clips π g.t.fy m).lift g.t.fy.plainHead.eff j).ok (c.brace A, 0) :=
  ⟨(c.slice j).live.usage, (c.slice j).live.width, A.bound j⟩

abbrev belt (A : Bight π) :
    Zip (K := (fleet π m).bup) (scan π m)
      (c.flat.pilot.seat A.spool)
      (fun j => (c.slice j).pilot.seat (A.tag j)) :=
  zip _ (e.moor (c.brace A, 0)) (c.tie A)

variable {A B : Bight π}

abbrev cleat (f : L.Line A.spool B.spool) :
    ((L.years.clips π g.t.fy m).grove.seeds g.t.fy.plainHead.eff).edge
      (c.brace A, 0) (c.brace B, 0) :=
  @DG.Graph.BoxEdge.horizontal (L.years.clips π g.t.fy m).grove.graph
    (relief g.t.fy.plainHead.eff) (c.brace A) (c.brace B)
    ⟨Shoot.fromWire (L.years.machine m) (c.brace A).grain (c.brace B).grain rfl f.1,
      (L.years.portOpen L.U g.t.fy m).fromWire
        (x := (c.brace A).grain) (y := (c.brace B).grain)
        rfl (f := f.1) f.2⟩ _

lemma drive (f : Knot A B) :
    (c.belt e A).Follows (c.belt e B) (c.flat.pilot.drive f.line)
      (fun j => (c.slice j).pilot.drive (f.cross j)) := by
  refine follows (e.haul (c.cleat f.line)) ?_
  filter_upwards [e.total.has (c.cleat f.line)] with j hj
  exact e.sees (c.cleat f.line) j hj (c.tie A j) (c.tie B j)

lemma export_zip (z : Crossed c.washed c.coin c.coins e) :
    ∃ t, (c.belt e c.baggage).Follows t c.flat.view (fun j => (c.slice j).view) := by
  obtain ⟨n,r⟩ := z
  obtain ⟨f,hf⟩ := r g.Ω
  exact ⟨zip (scan π m) n (fun _ => trivial), follows f (hf.mono fun _ h => h _)⟩

end Carton
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
