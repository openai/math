module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Easel.Prime.Certain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.High

/-!
# Reels from the wall
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
open LatticeModifications Fock Press
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S} [W.Sound]
  {Y : Type} {P : Plate K Y}
  {σ : Type} [Fintype σ] {d : σ → ℕ}
  {A T : DGCat.{0}} [Stable A] [Stable T] {J : Type}
  {p : J → Price A.triCat} {q : J → Price (Probe.cat ℚ d T).triCat}
  {v : P.graph.Rep A.Obj} {F : Enh A (Probe.cat ℚ d T)}
  {R : Tincture W T}

namespace Easel.Prime

variable [Nonempty J] {e : Easel R v F} (b : e.Prime p q)
include b

set_option backward.isDefEq.lazyProjDelta false

private abbrev mural (g : Diag P.graph.shape A) (p : J → Price A.triCat)
    (q : J → Price (Probe.cat ℚ d T).triCat) (F : Enh A (Probe.cat ℚ d T)) :
    Mural (B := ⟨F.comp g,q⟩) (lot g F p q) P.edge :=
  ⟨fun f => g.sketch.map f⟩

private lemma ready (g : Diag P.graph.shape A) (spec : (lot g F p q).Spec .full)
    (t : g.sketch ≅ v) :
    (mural g p q F).Ready (len _) e.time.wallpaper where
  spec := spec
  nonempty := inferInstance
  narrow i j := b.bright.iso (Graph.Rep.isoAt t.symm) i j 1 one_pos
  covers := by
    refine ⟨?_,fun f => ⟨f,rfl⟩⟩
    intro i
    have h := e.frame.ofPost.id b.certain b.staff i
    let f := e.staff.emit i.y (aid (W.F i.X))
    refine ⟨f,?_⟩
    apply (cancel_mono (t.hom.app i)).mp
    exact (t.hom.naturality f).trans ((congrArg (t.hom.app i ≫ ·) h).trans (by simp))
  venue := by
    obtain ⟨Q,w,z⟩ := b.height
    refine ⟨Q,R.enter,w,z,?_⟩
    let x := Graph.Rep.isoPost t.symm F.h
    let r := e.frame.carry x
    refine ⟨fun i => (r.tag i).ink, fun i => (r.tag i).high,?_, fun _ _ f => r.edge f⟩
    intro i
    obtain ⟨z,k⟩ := high_box (b.ticks.carry x i)

    exact ⟨z, fun x y => k x y⟩

omit b [W.Sound] [Nonempty J] in
private lemma cross {a : Reel W.wired A.triCat} {v' : P.graph.Rep A.Obj} (t : v ≅ v')
    {X Y i j} (f : Mor X Y) (g : P.edge i j) :
    a.map f (v.map g) ≫ (a.left Y).map (t.hom.app j) =
      (a.left X).map (t.hom.app i) ≫ a.map f (v'.map g) := by
  change _ ≫ a.map _ _ = a.map _ _ ≫ _
  rw [← a.map_comp,← a.map_comp,Mor.seq_aid,Mor.aid_seq,t.hom.naturality]


lemma runs [HotelLaw] : ∃ a, e.Runs p a := by
  obtain ⟨g,⟨t⟩,spec⟩ := b.cured
  have z := HotelLaw.solve (b.ready g spec t)
  let f := e.staff.wall e.chain e.time
  have ex (s) : ∃ a, (mural g p q F).Plays (len _) (f s) a :=
    z.extend (W.len_pair s) (b.staff.valid e.time b.chain s)
  choose a h using ex
  refine ⟨a, ?_, fun s => (h s).projects, ?_⟩
  · intro s
    obtain ⟨w,hw⟩ := (h s).on_wire
    let j X i := ((a s).left X).mapIso (Graph.Rep.isoAt t.symm i) ≪≫ w X i ≪≫
      Graph.Rep.isoAt t _
    refine ⟨(h s).lifts, j, ?_⟩
    intro X Y i k x y
    let m := a s
    change m.map x _ ≫ (m.left Y).map (t.symm.hom.app k) ≫ (w Y k).hom ≫ t.hom.app _ =
      ((m.left X).map (t.symm.hom.app i) ≫ (w X i).hom ≫ t.hom.app _) ≫ _
    have t0 : m.map x (g.sketch.map y) ≫ (w Y k).hom =
        (w X i).hom ≫ g.sketch.map ((f s).send x y) :=
      hw x y
    rw [← Category.assoc,cross,Category.assoc,← Category.assoc (m.map _ _),t0,
      Category.assoc,t.hom.naturality]
    rw [Category.assoc,Category.assoc]

    rfl
  · exact fun hQ s =>
      z.pair (W.exterior_coherent s) W.len_pair (b.staff.compatible e.time b.chain s) h hQ

end Easel.Prime

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
