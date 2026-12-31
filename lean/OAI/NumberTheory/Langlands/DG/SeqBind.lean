module

public import OAI.NumberTheory.Langlands.DG.SeqClient
public import OAI.NumberTheory.Langlands.DG.Presented
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Detection on script generators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open _root_.CategoryTheory

namespace seq

variable {R D T : DGCat.{0}} [Stable D] [Stable T]

private theorem sends {X Y Z : Diag seq D} {u : X ⟶ Y} {v : Y ⟶ Z}
    (t : (seq ⤇ D).triCat.tri u v) (h : IsColim u) (F : Enh D T) :
    IsNull (((Z.pre T).h).obj F) ↔ IsColim ((F.post seq).h.map u) :=
  ((isColim_iff ((F.post seq).exact t)).trans (and_iff_right (h.isConst.comp F))).symm

theorem stable_realizes (P : Diag seq R → Prop) (j : Enh R D) :
    (D ⇉ T).triCat.Stable (Realizes P j) := by
  refine TriCat.stable_forall fun X => TriCat.stable_forall fun _ =>
    TriCat.stable_forall fun Y => TriCat.stable_forall fun u =>
    TriCat.stable_forall fun h => ?_
  obtain ⟨z,v,t⟩ := (seq ⤇ D).triCat.cone u
  have n := stable_isNull.comap (z.pre T).exact
  exact n.congr (sends t h)

end seq

/-- Generator test, between these two enhancements. -/
structure Ties {R : Type} [SmallCategory R] {D T : DGCat.{0}}
    (g : R ⥤ D.Obj) (F G : Enh D T) : Prop where
  noNeg : (D ⇉ T).NoNeg F G
  bijective : Function.Bijective (onGen g (F := F) (G := G))


namespace Ties
variable {R : Type} [SmallCategory R] {D T : DGCat.{0}}
  {g : R ⥤ D.Obj} {F G : Enh D T}

theorem ext (h : Ties g F G) {u v : F ⟶ G}
    (e : ∀ a, atV u (g.obj a) = atV v (g.obj a)) : u = v :=
  h.bijective.injective (NatTrans.ext (funext e))

theorem lift (h : Ties g F G) (η : g ⋙ F.h ⟶ g ⋙ G.h) :
    ∃ u : F ⟶ G, ∀ a, atV u (g.obj a) = η.app a := by
  obtain ⟨u,rfl⟩ := h.bijective.surjective η
  exact ⟨u,fun _ => rfl⟩

theorem lift_iso (h : Ties g F G) (k : Ties g G F)
    (h₁ : Ties g F F) (h₂ : Ties g G G)
    (η : g ⋙ F.h ≅ g ⋙ G.h) :
    ∃ i : F ≅ G, ∀ a, atV i.hom (g.obj a) = η.hom.app a := by
  obtain ⟨u,x⟩ := h.lift η.hom
  obtain ⟨v,y⟩ := k.lift η.inv
  refine ⟨⟨u,v,h₁.ext (fun a => ?_),h₂.ext (fun a => ?_)⟩, x⟩
  · rw [atV_comp,x,y,atV_id]
    exact (η.app a).hom_inv_id
  · rw [atV_comp,y,x,atV_id]
    exact (η.app a).inv_hom_id

end Ties


namespace seq

private theorem noNeg_reflect {C C' : DGCat.{0}} [Stable C] [Stable C']
    {S : C.Obj → Prop} (s : C.triCat.Stable S)
    {F : C.triCat.Obj ⥤ C'.triCat.Obj} (e : C.triCat.Exact F)
    (m : ∀ X Y, S X → S Y → Function.Bijective (F.map (X := X) (Y := Y)))
    {X Y} (x : S X) (y : S Y) (h : C'.NoNeg (F.obj X) (F.obj Y)) : C.NoNeg X Y := by
  rw [DGCat.noNeg_shift] at h ⊢
  intro n hn
  have z := TriCat.shift_ind (p := fun n => S (C.triCat.shift Y n))
    (by simpa using y) (fun _ => (s.susp (C.triCat.susp_shift ..)).symm) n
  let i := (e.shift Y n).some
  exact ⟨fun f g => (m _ _ x z).injective ((cancel_mono i.hom).mp ((h n hn).allEq _ _))⟩


variable {A : Type} [SmallCategory A] {R D T : DGCat.{0}} [Stable D] [Stable T]
  {P : Diag seq R → Prop} {j : Enh R D} {F G : Enh D T}

theorem ScriptUP.ties {g : A ⥤ R.Obj} (up : ScriptUP P j T)
    (a : Realizes P j F) (b : Realizes P j G)
    (c : Control R T g)
    (n : ∀ i k, T.NoNeg (F.ob (j.ob (g.obj i))) (G.ob (j.ob (g.obj k)))) :
    Ties (g ⋙ j.h) F G where
  noNeg := noNeg_reflect (C' := R ⇉ T) (stable_realizes P j) (j.pre T).exact up.bijective a b (c.noNeg n)
  bijective := by
    constructor
    · intro u v h
      apply (up.bijective _ _ a b).injective
      apply c.ext n
      intro i
      rw [atV_pre,atV_pre]
      exact congrArg (fun η => NatTrans.app η i) h
    · intro η
      obtain ⟨w,t⟩ := c.lift_app (F := F.comp j) (G := G.comp j) n η.app
        (fun f => by
          rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map]
          exact η.naturality f)
      obtain ⟨u,rfl⟩ := (up.bijective _ _ a b).surjective w
      exact ⟨u,NatTrans.ext (funext fun i =>
        (atV_pre j u (g.obj i)).symm.trans (t i))⟩

end seq
end OAI.NumberTheory.Langlands.DG

