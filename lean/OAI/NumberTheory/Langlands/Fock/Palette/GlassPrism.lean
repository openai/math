module
public import OAI.NumberTheory.Langlands.Fock.Reel.ReelMirror
public import OAI.NumberTheory.Langlands.Fock.Palette.Tint.TintIso
import OAI.NumberTheory.Langlands.SliceLift
import OAI.NumberTheory.Langlands.DG.Whisk

/-! From wire tints to reel action on the display. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Palette

open DG _root_.CategoryTheory

set_option backward.isDefEq.lazyProjDelta false

variable {V : Type} {wire : V → V → Type}
    {A B D : DGCat.{0}} {b : Palette wire B}
    {E : Ac.{0}} {j : E ⥤ A.Obj} {π : Enh B D} (k : Mirror b π)

variable {L N : B.Obj ⥤ B.Obj}

@[instance_reducible]
def View.display (p : View k.gentle L) : View k.lit (L ⋙ π.h) where
  repr := π.comp p.repr
  valid := k.down p.valid
  iso := NatIso.ofComponents (fun X => π.h.mapIso (p.iso.app X)) fun f => by
    rw [DGCat.Obj.comp_h_map]
    exact ((p.map f).map π.h).eq

lemma Raises.display {p : View k.gentle L} {n : View k.gentle N} {u} (h : Raises p n u) :
    Raises (p.display k) (n.display k) (fun X => π.h.map (u X)) := by
  obtain ⟨α,t⟩ := h
  refine ⟨postMap π α, fun X => ?_⟩
  rw [atV_postMap]
  exact (t X).map _

variable {M : Bia A D D} (l : ∀ x, k.lit ((M.left (j.obj x)).comp π))

@[instance_reducible]
def lamp (x) (g : k.lit ((M.left (j.obj x)).comp π)) :
    View k.lit (π.h ⋙ (M.left (j.obj x)).h) :=
  ⟨_, g, NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    rw [DGCat.Obj.comp_h_map]
    exact Through.refl _⟩

lemma lampRaises {x y} (g : Mor x y) :
    Raises (lamp k x (l x)) (lamp k y (l y))
      (fun X => (M.right (π.ob X)).h.map (j.map g.cat)) := by
  refine ⟨preMap π (M.table.h.map (j.map g.cat)), fun X => ?_⟩
  rw [atV_preMap, Bia.table_map]
  exact Through.refl _

variable {T : Type} {tick : T → T → Type} {w : Wallpaper E wire tick}
    {m} {f : w.Move m} [Stable B] {R : Reel E B.triCat}

/-- Comparison isomorphisms between actions on displays.
On generator vertices they factor through the tint. -/
structure Ray (q : (b.push π).Tint j f M)
    (e : ∀ x i, R x (b.obj i) ≅ b.obj (f.dest x i)) where
  app (x X) : M.obj (j.obj x) (π.ob X) ≅ π.ob (R x X)
  natural {x y X Y} (g : Mor x y) (a : X ⟶ Y) :
    Through (app x X) (app y Y)
      (M.map (j.map g.cat) (π.h.map a))
      (π.h.map (R.map g a))
  vertex (x i) : (app x (b.obj i)).hom ≫ π.h.map (e x i).hom = (q.hue x i).hom

include l in
lemma Tint.ray (q : (b.push π).Tint j f M) (h : R.Admits k.gentle)
    (e : ∀ x i, R x (b.obj i) ≅ b.obj (f.dest x i))
    (nat : ∀ {x y i v} (g : Mor x y) (a : wire i v),
      Through (e x i) (e y v) (R.map g (b.arr a)) (b.arr (f.send g a))) :
    Nonempty (Ray q e) := by
  obtain ⟨p,h⟩ := h
  choose u r atB using fun x =>
    k.test_down.raise_iso (lamp k x (l x)) ((p x).display k)
      (fun i => q.hue x i ≪≫ (π.h.mapIso (e x i)).symm)
      (fun a => (q.fixed x (k.steps.wireOf a)).trans ((nat (aid x) _).map _).symm)
  have one {x y} (g : Mor x y) (X) :
      Through ((u x).app X) ((u y).app X)
        ((M.right (π.ob X)).h.map (j.map g.cat))
        (π.h.map (R.hand g X)) := by
    refine Raises.ext k.test_down ((lampRaises k l g).comp (r y))
      ((r x).comp ((h g).display k)) (fun i => ?_) X
    rw [atB, atB]
    have z := nat g (k.steps.loop i)
    rw [k.steps.arr_loop] at z
    exact (q.loop g _ (k.steps.arr_loop i)).trans ((z.map _).symm)
  refine ⟨fun x => (u x).app, ?_, ?_⟩
  · intro x y X Y g a
    rw [Reel.map_decomp, Functor.map_comp]
    exact (one g X).comp ((u y).hom.naturality _)
  · intro x i
    change (u x).hom.app _ ≫ (π.h.mapIso (e x i)).hom = _
    rw [atB, Iso.trans_hom, Category.assoc, Iso.symm_hom,
      Iso.inv_hom_id, Category.comp_id]

end OAI.NumberTheory.Langlands.Fock.Palette
