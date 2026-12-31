module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Crew
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-! # Spray gives pre-book representatives -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Bench DG PIT Filter

namespace Chart
variable {x : Plan s} (z : Chart x)

abbrev clips :=
  x.late.clips x.tide.sampler z.p.F z.m.fast

theorem clip_valid : z.clips.Valid where
  ae _ := Iff.rfl
  year := .of_forall fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Live.spray {z : Chart x} {a : x.Flag} (l : z.Live a) :
    z.clips.Spray a.fast (fun _ => a.skiff.width) :=
  ⟨l.fast, .of_forall (fun i => l.row i), x.late.portOpen .., z.clip_valid⟩

abbrev book := z.songbook.bup

abbrev PlanSea (x : Plan s) :=
  Thread.raft x.tide.late x.late.waters x.late.portside

abbrev rowWire (X : z.late.wires) (i) (h : z.clips.Light X i) :
    (z.row i).wires :=
  z.clips.slice X i h

abbrev rowArr (X Y : z.late.wires) (f : Thread.Arr X Y) (i) (hx hy) :
    Thread.Arr (z.rowWire X i hx) (z.rowWire Y i hy) :=
  z.clips.strip X Y f i hx hy

variable {z} {a : x.Flag} (l : z.Live a)

/-- The sample identification on one row. -/
structure Gleam (W : (PlanSea x).Rep z.book.pre.Obj) (i : x.tide.Rows) where
  iso (X : z.late.wires) (h) :
    (W.obj X).1 i ≅ (l.row i).obj (z.rowWire X i h)
  square (X Y : z.late.wires) (f : Thread.Arr X Y) (hf hx hy hi) :
    (z.book.eval i).h.map (W.map (i := X) (j := Y) ⟨f, hf⟩) ≫ (iso Y hy).hom =
      (iso X hx).hom ≫ (l.row i).map _ _ (z.rowArr X Y f i hx hy) hi

abbrev rayRows (z : Chart x) :=
  x.late.clipRows x.tide.sampler z.p.F z.m.fast z.p.c

abbrev wave (i : x.tide.Rows) : (PlanSea x).Rep (z.row i).C.Obj :=
  ((z.clips.lift _ i).fill (z.rayRows i)).pre (l.spray.shoal _)

def sparkle (W : (PlanSea x).Rep z.book.pre.Obj) (i : x.tide.Rows)
    (e : W.post (z.book.eval i).h ≅ wave l i) :
    Gleam l W i where
  iso X hx := Graph.Rep.isoAt e X ≪≫ l.spray.ray (z.rayRows i) (l.row i) X hx
  square X Y f hf hx hy hi := by
    let g : (PlanSea x).edge X Y := ⟨f, hf⟩
    change _ ≫ (e.hom.app Y ≫ _) = (e.hom.app X ≫ _) ≫ _
    erw [← Category.assoc]
    have n : (z.book.eval i).h.map (W.map g) ≫ e.hom.app Y =
        e.hom.app X ≫ (wave l i).map g := e.hom.naturality g
    erw [n, Category.assoc, Category.assoc]
    exact congrArg (e.hom.app X ≫ ·)
      (l.spray.square (z.rayRows i) (l.row i) (Years.portOpen ..) X Y f hf hx hy hi)

theorem spume [BareLaw] (choir : z.Choir) :
    ∃ W : (PlanSea x).Rep z.book.pre.Obj,
      Nonempty (l.fast.run.post z.sample.h ≅ W.post z.book.q.h) ∧
        ∀ i, Nonempty (Gleam l W i) := by
  obtain ⟨W, rows, ⟨flat⟩⟩ := ((BareLaw.valid K z.p.c).sampled choir).issues
  let g := l.spray.shoal z.p.F.plainHead.eff
  refine ⟨W.pre g, ⟨?_⟩, fun i => ⟨sparkle l _ i ?_⟩⟩
  · exact Graph.Rep.isoPre flat.symm g
  · exact Graph.Rep.isoPre (rows i).some g

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
