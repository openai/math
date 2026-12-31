module

public import OAI.NumberTheory.Langlands.DG.Strict.ChangeReflection
public import OAI.NumberTheory.Langlands.DG.Cofiber
public import OAI.NumberTheory.Langlands.TriCat.TriAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory Limits

-- Reduces defeq cost for projections at this concrete shape
set_option backward.isDefEq.lazyProjDelta false

namespace arrow.Local

variable {C : DGCat} {x y : Diag arrow C}

theorem full (a : Local x) (f : x.ob true ⟶ y.ob true) : ∃ g : x ⟶ y, atV g true = f := by
  obtain ⟨_,_,h⟩ := arrow.full x y 0 f (IsZero.eq_of_src a ..)
  exact ⟨_,h⟩

private theorem iso_self (a : Local x) (f : x ⟶ x) (e : atV f true = 𝟙 _) : IsIso f :=
  arrow.isIso (by rw [IsZero.eq_of_src a (atV f false) (𝟙 _)]; infer_instance)
    (by rw [e]; infer_instance)

variable [Stable C]

private theorem kill {B : Type*} [Category B] [HasZeroMorphisms B]
    {X Y Z : B} (p : Z ⟶ X) (j : X ⟶ Z) {f : X ⟶ Y}
    (e : IsIso (j ≫ p)) (z : p ≫ f = 0) : f = 0 := by
  rw [← cancel_epi (j ≫ p),Category.assoc,z,comp_zero,comp_zero]

theorem faithful (a : Local x) {f g : x ⟶ y} (e : atV f true = atV g true) : f = g := by
  obtain ⟨z,p,t⟩ := (arrow ⤇ C).triCat.fiber (f-g)
  have q := (cod C).exact t
  have h : 𝟙 _ ≫ atV (f-g) true = 0 := by rw [Category.id_comp,atV_sub,e,sub_self]
  obtain ⟨i,k⟩ := q.lift h
  obtain ⟨j,rfl⟩ := a.full (y := z) i
  have := a.iso_self (j ≫ p) ((atV_comp ..).trans k)
  apply sub_eq_zero.mp
  exact kill p j this t.comp

theorem post {D : DGCat} [Stable D] (a : Local x) (F : Strict C D) :
    Local ((F.post arrow).h.obj x) :=
  F.exact.isZero a

end arrow.Local

namespace arrow

open scoped ZeroObject

variable {C : DGCat} [Stable C] {D : DGCat} [Stable D] {F : Strict C D}
    {x : Diag arrow D} {y : Diag arrow C}

private def Universal (F : Strict C D)
    {x : Diag arrow D} {y : Diag arrow C} (u : x ⟶ (F.post arrow).h.obj y) :=
  ∀ z, Local z → Function.Bijective (fun f : y ⟶ z => u ≫ (F.post arrow).h.map f)

private theorem transfer {u : x ⟶ (F.post arrow).h.obj y} (r : Universal F u) :
    ∃ u' : (reflect D).obj x ⟶ (F.post arrow).h.obj ((reflect C).obj y), Universal F u' := by
  obtain ⟨v,e⟩ := (((reflect_local y).post F).universal x).2
    (u ≫ (F.post arrow).h.map (η C y))
  beta_reduce at e
  refine ⟨v,fun z a => ?_⟩
  have w : (η D x ≫ ·) ∘ (fun f : (reflect C).obj y ⟶ z => v ≫ (F.post arrow).h.map f) =
      (fun f => u ≫ (F.post arrow).h.map f) ∘ (η C y ≫ ·) :=
    funext (fun f => by
      rw [Function.comp_apply,← Category.assoc,e,Category.assoc,Function.comp_apply,
          Functor.map_comp])
  rw [← ((a.post F).universal x).of_comp_iff',w]
  exact (r z a).comp (a.universal y)

private theorem universal {u : x ⟶ (F.post arrow).h.obj y}
    (r : Universal F u) (a : Local x) (b : Local y) :
    F.Reflects (Y := y.ob true) (atV u true) := by
  have p (z : Diag arrow C) (c : Local z) :
      Function.Bijective (fun f : y.ob true ⟶ z.ob true => atV u true ≫ F.h.map f) := by
    have h (f : y ⟶ z) :
        atV (u ≫ (F.post arrow).h.map f) true = atV u true ≫ F.h.map (atV f true) := by
      rw [atV_comp,atV_post]
    constructor
    · intro f g e
      obtain ⟨f,rfl⟩ := b.full (y := z) f
      obtain ⟨g,rfl⟩ := b.full (y := z) g
      rw [(r z c).1 (show u ≫ (F.post arrow).h.map f = u ≫ (F.post arrow).h.map g from
        a.faithful ((h f).trans (e.trans (h g).symm)))]
    intro k
    obtain ⟨l,rfl⟩ := a.full (y := (F.post arrow).h.obj z) k
    obtain ⟨f,rfl⟩ := (r z c).2 l
    exact ⟨_,(h f).symm⟩
  exact fun Z => p (mk (0 : 0 ⟶ Z)) (isZero_zero _)

theorem reflection (h : ∀ i, F.HasReflection (x.ob i)) :
    F.HasReflection ((cofiber D).obj x) := by
  obtain ⟨y,u,r⟩ := Strict.hasReflection_diag h
  obtain ⟨_,p⟩ := transfer (u := u) (fun z _ => r z)
  exact ⟨_,_,universal p (reflect_local x) (reflect_local y)⟩

end arrow

namespace Strict

variable {C : DGCat} [Stable C] {D : DGCat} [Stable D] {F : Strict C D}

theorem HasReflection.cone {X Y Z} (a : F.HasReflection X) (b : F.HasReflection Y)
    (e : D.triCat.ext X Y Z) : F.HasReflection Z := by
  obtain ⟨f,g,t⟩ := e
  have h := arrow.reflection (F := F) (x := arrow.mk f) (fun | false => a | true => b)
  have k := arrow.cofiber_tri (arrow.mk f)
  have l : D.triCat.tri f ((arrow.ι D).app (arrow.mk f)) := by
    rwa [arrow.mk_arr] at k
  obtain ⟨i,_⟩ := l.cone_iso t
  exact h.iso i

end Strict
end OAI.NumberTheory.Langlands.DG
