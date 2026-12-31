module

public import OAI.NumberTheory.Langlands.BUP.Map
import OAI.NumberTheory.Langlands.BUP.UltraHom

/-! Naturality for comparison of maps between ultraproducts, on raw data. -/

namespace OAI.NumberTheory.Langlands.BUP

open DG CategoryTheory Functor

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {C : I → DGCat.{0}} {D : J → DGCat.{0}}
  [∀ i, Stable (C i)] [∀ j, Stable (D j)]
  {K : BUP U C} {L : BUP V D}
  {p : J → I} {f : ∀ j, C (p j) ⟶ D j} {F : K.cat ⟶ L.cat}

private theorem route (v : K.Via L p f F) :
    ∃ g : K.pre.Obj ⥤ L.pre.Obj,
      Nonempty (K.q.h ⋙ F.h ≅ g ⋙ L.q.h) ∧
      ∀ j, Nonempty (g ⋙ (L.eval j).h ≅ (K.eval (p j)).h ⋙ (f j).h) := by
  obtain ⟨g, h, e⟩ := v
  exact ⟨g.h, ⟨isoWhiskerRight (DMap.hMk K.q).symm _ ≪≫
    (DMap.hComp K.promote F).symm ≪≫ eqToIso (congrArg DMap.h e.symm) ≪≫
    DMap.hComp g L.promote ≪≫ isoWhiskerLeft _ (DMap.hMk L.q)⟩,
    fun j ↦ ⟨isoWhiskerLeft _ (L.eval j).hArr.symm ≪≫
      (DMap.hComp g (L.small j)).symm ≪≫ eqToIso (congrArg DMap.h (h j)) ≪≫
      DMap.hComp (K.small _) (f j) ≪≫ isoWhiskerRight (K.eval _).hArr _⟩⟩

private theorem sq {A B : Type*} [Category A] [Category B]
    {u v : A ⥤ B} (t : u ≅ v) {x y : A} {X Y : B}
    (a : v.obj x ≅ X) (b : v.obj y ≅ Y)
    {r : x ⟶ y} {s : X ⟶ Y}
    (h : v.map r ≫ b.hom = a.hom ≫ s) :
    u.map r ≫ (t.app y ≪≫ b).hom = (t.app x ≪≫ a).hom ≫ s := by
  change u.map r ≫ t.hom.app y ≫ b.hom = (t.hom.app x ≫ a.hom) ≫ s
  rw [← Category.assoc, t.hom.naturality, Category.assoc, h, Category.assoc]

public theorem Via.weave (v : K.Via L p f F) {α : Type*}
    (x : α → K.pre.Obj) (y : α → L.pre.Obj)
    (e : ∀ a j, (f j).obj ((x a).1 (p j)) ≅ (y a).1 j) :
    ∃ t : ∀ a, F.obj (K.ob (x a)) ≅ L.ob (y a),
      ∀ {a b} (r : x a ⟶ x b) (s : y a ⟶ y b),
        (∀ j, (f j).h.map ((K.eval (p j)).h.map r) ≫ (e b j).hom =
          (e a j).hom ≫ (L.eval j).h.map s) →
        F.h.map (K.q.h.map r) ≫ (t b).hom = (t a).hom ≫ L.q.h.map s := by
  obtain ⟨g, ⟨u⟩, h⟩ := route v
  have make (a : α) := L.pre_iso_exists (X := g.obj (x a)) (Y := y a)
    (fun j ↦ (h j).some.app (x a) ≪≫ e a j)
  choose m hm using make
  refine ⟨fun a ↦ u.app (x a) ≪≫ L.q.h.mapIso (m a), ?_⟩
  intro a b r s k
  have d : g.map r ≫ (m b).hom = (m a).hom ≫ s := by
    apply L.pre_hom_ext
    intro j
    rw [Functor.map_comp, Functor.map_comp, hm, hm]
    exact sq (h j).some (e a j) (e b j) (r := r) (k j)
  refine sq u (L.q.h.mapIso (m a)) (L.q.h.mapIso (m b)) (r := r) ?_
  change L.q.h.map (g.map r) ≫ L.q.h.map _ = L.q.h.map _ ≫ L.q.h.map s
  rw [← Functor.map_comp, ← Functor.map_comp, d]

end OAI.NumberTheory.Langlands.BUP
