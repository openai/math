module

public import OAI.NumberTheory.Langlands.Fock.Chart
public import OAI.NumberTheory.Langlands.SliceLift

/-! Binary operations from pure generators. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false
set_option backward.isDefEq.respectTransparency false

variable {A : DGCat.{0}} {E : Ac.{0}} {j : E ⥤ A.Obj}
    {m : BiAF E E E}

namespace Weft

section

variable (b : Bia A A A)

theorem make (d : ∀ x y, b.obj (j.obj x) (j.obj y) ≅ j.obj (m x y))
    (h : ∀ {x x' y y'} (f : Mor x x') (g : Mor y y'),
      b.map (j.map f.cat) (j.map g.cat) ≫ (d x' y').hom =
      (d x y).hom ≫ j.map (m.map f g).cat) :
    Nonempty (Weft j m) := by
  have link (x y) : Chart j (m x y) (b.obj (j.obj x) (j.obj y)) (cord (d x y).inv) :=
    (Cord.isIso_iff (d x y).inv).mp (by infer_instance)
  refine ⟨⟨b, _, link, fun {x x' y y'} f g => ⟨link x y,link x' y',?_⟩⟩⟩
  change cord (d x y).inv ≫ₛ cord (b.map (j.map f.cat) (j.map g.cat)) =
    cord (j.map _) ≫ₛ cord (d x' y').inv
  rw [Cord.seq_cord, Cord.seq_cord]
  apply Cord.congr
  apply (cancel_mono (d x' y').hom).mp
  rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

theorem of_slices
    (d : ∀ x, j ⋙ (b.left (j.obj x)).h ≅ (m.left x).cat ⋙ j)
    (h : ∀ {x x'} (f : x ⟶ x') (y),
      (b.right (j.obj y)).h.map (j.map f) ≫ (d x').hom.app y =
      (d x).hom.app y ≫ j.map ((m.right y).cat.map f)) :
    Nonempty (Weft j m) := by
  refine make b (fun x y => (d x).app y) ?_
  intro x x' y y' f g
  have k :
      (b.left (j.obj x')).h.map (j.map g.cat) ≫ (d x').hom.app y' =
      (d x').hom.app y ≫ j.map ((m.left x').cat.map g.cat) :=
    (d x').hom.naturality _
  have w : (m.right y).cat.map f.cat ≫ (m.left x').cat.map g.cat = (m.map f g).cat := by
    change m.map f (aid y) ≫ₐ m.map (aid x') g = m.map f g
    rw [← m.map_seq, Mor.seq_aid, Mor.aid_seq]
  change b.map _ _ ≫ (d x').hom.app y' = (d x).hom.app y ≫ _
  rw [Bia.map, Category.assoc, k, ← Category.assoc, h, Category.assoc, ← j.map_comp, w]

end
end Weft

variable [Stable A] [j.Additive]

theorem Portal.weft (p : Portal j) (n : ∀ x y, A.NoNeg (j.obj x) (j.obj y))
    (m : BiAF E E E) :
    Nonempty (Weft j m) := by
  choose F g using fun x => p.lift ((m.left x).cat ⋙ j) (fun _ _ => n _ _)
  let d (x) : j ⋙ (F x).h ≅ (m.left x).cat ⋙ j := (g x).some.symm
  have v (x x' y y') : A.NoNeg ((F x).ob (j.obj y)) ((F x').ob (j.obj y')) :=
    (n _ _).of_iso ((d x).symm.app y) ((d x').symm.app y')
  have adj (x x' : E) (f : x ⟶ x') :
      ∃ α : F x ⟶ F x', ∀ y,
        atV α (j.obj y) ≫ (d x').hom.app y = (d x).hom.app y ≫ j.map ((m.right y).cat.map f) := by
    obtain ⟨α,k⟩ := (p.control A).lift (v x x')
      ((d x).hom ≫ CategoryTheory.Functor.whiskerRight (m.leftAT (.ofCat f)).cat j ≫ (d x').inv)
    refine ⟨α, fun y => ?_⟩
    rewrite [k]
    dsimp only [NatTrans.comp_app]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  obtain ⟨b,e,k⟩ := p.bia F j.obj (𝟭 A.Obj) (fun y => (m.right y).cat ⋙ j)
    (fun x y => (d x).app y) (fun x x' => (p.control A).noNeg (v x x'))
    (fun x x' _ _ => (p.control A).ext (v x x')) adj
  refine Weft.of_slices b
    (fun x => ((CategoryTheory.Functor.whiskeringLeft _ _ _).obj j).mapIso (underlyingIso (e x)) ≪≫ d x) ?_
  intro x x' f y
  exact (k x x' f y).trans (Category.assoc _ _ _).symm

end OAI.NumberTheory.Langlands.Fock
