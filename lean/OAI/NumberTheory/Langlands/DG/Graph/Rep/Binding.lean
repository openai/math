module

public import OAI.NumberTheory.Langlands.DG.QuiverRep
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-! Agreement on a graph as criterion for enhanced maps. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph.Rep

open CategoryTheory
variable {Q : Graph} {C D E : DGCat.{0}} (X : Q.Rep C.Obj)

/-- Evaluation functor on the given generators. -/
def onGen (D : DGCat.{0}) : Enh C D ⥤ Q.Rep D.Obj :=
  underlying C D ⋙ X.postMap

variable {F G : Enh C D}

/-- Evaluate an enhanced transformation. -/
abbrev action (u : F ⟶ G) : X.post F.h ⟶ X.post G.h :=
  (X.onGen D).map u

/-- The visible part on generators specifies enhanced transformations
between these functors. -/
def Binds (F G : Enh C D) : Prop :=
  Function.Bijective (fun u : F ⟶ G => X.action u)

theorem binds_iff :
    X.Binds F G ↔
      (∀ (u v : F ⟶ G), (∀ a, atV u (X.obj a) = atV v (X.obj a)) → u = v) ∧
      ∀ e : X.post F.h ⟶ X.post G.h, ∃ u : F ⟶ G, ∀ a, atV u (X.obj a) = e.app a := by
  constructor
  · intro h
    refine ⟨fun _ _ e => h.injective (hom_ext e), fun e => ?_⟩
    obtain ⟨u,rfl⟩ := h.surjective e
    exact ⟨u,fun _ => rfl⟩
  · rintro ⟨h,g⟩
    refine ⟨fun _ _ e => h _ _ (fun a => congrArg (fun z => Hom.app z a) e), fun e => ?_⟩
    obtain ⟨u,r⟩ := g e
    exact ⟨u,hom_ext r⟩

namespace Binds
variable {X}

theorem ext (h : X.Binds F G) {u v : F ⟶ G}
    (e : ∀ a, atV u (X.obj a) = atV v (X.obj a)) : u = v :=
  h.injective (hom_ext e)

theorem lift (h : X.Binds F G) (e : X.post F.h ⟶ X.post G.h) :
    ∃ u : F ⟶ G, ∀ a, atV u (X.obj a) = e.app a :=
  ((binds_iff X).mp h).2 e

theorem lift_iso (h : X.Binds F G) (k : X.Binds G F)
    (h₁ : X.Binds F F) (h₂ : X.Binds G G)
    (e : X.post F.h ≅ X.post G.h) :
    ∃ i : F ≅ G, ∀ a, atV i.hom (X.obj a) = e.hom.app a := by
  obtain ⟨u,x⟩ := h.lift e.hom
  obtain ⟨v,y⟩ := k.lift e.inv
  refine ⟨⟨u,v,h₁.ext (fun a => ?_),h₂.ext (fun a => ?_)⟩, x⟩
  · rw [atV_comp,x,y,atV_id]
    exact (isoAt e a).hom_inv_id
  · rw [atV_comp,y,x,atV_id]
    exact (isoAt e a).inv_hom_id

theorem post {I J : Enh D E} (h : X.Binds (I.comp F) (J.comp F))
    (k : Function.Bijective (fun u : I ⟶ J => (F.pre E).h.map u)) :
    (X.post F.h).Binds I J := by
  rw [binds_iff]
  constructor
  · intro u v a
    apply k.injective
    apply h.ext
    intro i
    rw [atV_pre,atV_pre]
    exact a i
  · intro e
    let e' : X.post (I.comp F).h ⟶ X.post (J.comp F).h :=
      ⟨e.app, fun {i j} g => by
        dsimp only [Rep.post]
        rw [DGCat.Obj.comp_h_map, DGCat.Obj.comp_h_map]
        exact e.naturality g⟩
    obtain ⟨u,a⟩ := h.lift e'
    obtain ⟨v,rfl⟩ := k.surjective u
    exact ⟨v,fun i => (atV_pre F v (X.obj i)).symm.trans (a i)⟩

private theorem clip {A B : Type} [SmallCategory A] [SmallCategory B]
    (F G : A ⥤ B) {x y} (i : x ≅ y) (u : F.obj y ⟶ G.obj y) :
    (F.map i.hom ≫ u ≫ G.map i.inv) ≫ G.map i.hom = F.map i.hom ≫ u := by simp

theorem of_iso {Y : Q.Rep C.Obj} (h : X.Binds F G) (i : X ≅ Y) :
    Y.Binds F G := by
  rw [binds_iff]
  constructor
  · intro u v a
    apply h.ext
    intro j
    rw [← cancel_mono (G.h.map (isoAt i j).hom),
      ← atV_nat, ← atV_nat, a]
  · intro e
    obtain ⟨u,a⟩ := h.lift ((isoPost i _).hom ≫ e ≫ (isoPost i _).inv)
    refine ⟨u, fun j => ?_⟩
    rw [← cancel_epi (F.h.map (isoAt i j).hom), atV_nat, a]
    exact clip F.h G.h (isoAt i j) (e.app j)

end Binds
end OAI.NumberTheory.Langlands.DG.Graph.Rep
