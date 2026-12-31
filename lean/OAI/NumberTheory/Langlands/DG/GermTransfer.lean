module

public import OAI.NumberTheory.Langlands.DG.GermFamily.Desc
public import OAI.NumberTheory.Langlands.DG.GermFamily.HZero
public import OAI.NumberTheory.Langlands.DG.Strict.DGStrict
public import Mathlib.Order.Filter.CountableInter

/-!
# Descent of liftability along a germ product

A lift of a countable graph diagram in H⁰ to the germ of an indexed family,
over a constant target, gives eventual lifts to individual factors if the
filter is countably complete. This lets us handle not only finite but also
sequential attachments in saturation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Filter

/-- Ordinary graph diagram. -/
structure Thread {V E : Type} (a b : E → V) (C : Type) [Category C] where
  obj : V → C
  edge (e) : obj (a e) ⟶ obj (b e)

variable {V E : Type} {a b : E → V}

namespace Thread

variable {C D H : Type} [Category C] [Category D] [Category H]

def Same (x y : Thread a b C) : Prop :=
  ∃ u : ∀ v, x.obj v ≅ y.obj v,
    ∀ e, x.edge e ≫ (u _).hom = (u _).hom ≫ y.edge e

theorem Same.trans {x y z : Thread a b C} (h : Same x y) (k : Same y z) :
    Same x z := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨w,hw⟩ := k
  refine ⟨fun v => u v ≪≫ w v,fun e => ?_⟩
  rw [Iso.trans_hom,Iso.trans_hom, ← Category.assoc, hu, Category.assoc, hw, Category.assoc]

def map (x : Thread a b C) (F : C ⥤ D) : Thread a b D where
  obj v := F.obj (x.obj v)
  edge e := F.map (x.edge e)

theorem of_nat {F G : C ⥤ D} (u : F ≅ G) (x : Thread a b C) :
    Same (x.map F) (x.map G) :=
  ⟨fun v => u.app (x.obj v), fun e => u.hom.naturality (x.edge e)⟩

theorem Same.map {x y : Thread a b C} (h : Same x y) (F : C ⥤ D) :
    Same (x.map F) (y.map F) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun v => F.mapIso (u v), fun e => ?_⟩
  exact (F.map_comp ..).symm.trans ((congrArg F.map (hu e)).trans (F.map_comp ..))

def Lifts (x : Thread a b D) (F : C ⥤ D) : Prop :=
  ∃ y : Thread a b C, Same (y.map F) x

theorem map_surj (F : C ⥤ D) (ho : Function.Surjective F.obj)
    (hf : ∀ x y, Function.Surjective (@F.map x y)) :
    Function.Surjective (fun x : Thread a b C => x.map F) := by
  rintro ⟨x,f⟩
  obtain ⟨z,hz⟩ : ∃ z : V → C, (fun v => F.obj (z v)) = x := by
    choose z h using fun v => ho (x v)
    exact ⟨z,funext h⟩
  subst x
  choose g h using fun e => hf _ _ (f e)
  have : (fun e => F.map (g e)) = f := funext h
  subst f
  exact ⟨⟨z,g⟩,rfl⟩

end Thread

namespace GermFamily

open Thread

variable (s : GermFamily)

theorem reflect_iso {x y : s.P.Obj} (f : x ⟶ y) (h : IsIso (s.q.h.map f)) :
    ∀ᶠ i in s.l, IsIso ((s.p i).h.map f) := by
  obtain ⟨g,e⟩ := s.q_h_surjective _ _ (inv (s.q.h.map f))
  have l : s.q.h.map (f ≫ g) = s.q.h.map (𝟙 x) := by
    rw [Functor.map_comp,e,s.q.h.map_id,IsIso.hom_inv_id]
  have r : s.q.h.map (g ≫ f) = s.q.h.map (𝟙 y) := by
    rw [Functor.map_comp,e,s.q.h.map_id,IsIso.inv_hom_id]
  refine ((s.of_q_h l).and (s.of_q_h r)).mono fun i ⟨a,b⟩ => ?_
  rw [Functor.map_comp,(s.p i).h.map_id] at a b
  exact ⟨⟨_,a,b⟩⟩

variable [CountableInterFilter s.l] [Countable V] [Countable E]

theorem reflect_same (x y : Thread a b s.P.Obj) (h : Same (x.map s.q.h) (y.map s.q.h)) :
    ∀ᶠ i in s.l, Same (x.map (s.p i).h) (y.map (s.p i).h) := by
  obtain ⟨u,hu⟩ := h
  change ∀ v, s.q.h.obj (x.obj v) ≅ s.q.h.obj (y.obj v) at u
  choose f hf using fun v => s.q_h_surjective _ _ (u v).hom
  have iso : ∀ᶠ i in s.l, ∀ v, IsIso ((s.p i).h.map (f v)) :=
    eventually_countable_forall.mpr fun v => s.reflect_iso _ (by rw [hf]; infer_instance)

  have comm : ∀ᶠ i in s.l, ∀ e, (s.p i).h.map (x.edge e ≫ f _) =
      (s.p i).h.map (f _ ≫ y.edge e) :=
    eventually_countable_forall.mpr fun e =>
      s.of_q_h (by rw [Functor.map_comp,Functor.map_comp,hf,hf]; exact hu e)
  refine (iso.and comm).mono fun i ⟨hi,k⟩ => ?_
  refine ⟨fun v => @asIso _ _ _ _ _ (hi v),fun e => ?_⟩
  exact ((s.p i).h.map_comp ..).symm.trans ((k e).trans ((s.p i).h.map_comp ..))

variable {A : s.I → DGCat.{0}}

theorem transfer (f : ∀ i, Strict (s.C i) (A i)) (x : Thread a b (s.over A).P.Obj)
    (h : (x.map (s.over A).q.h).Lifts (s.act f).h) :
    ∀ᶠ i in s.l, (x.map ((s.over A).p i).h).Lifts (f i).h := by
  obtain ⟨y,k⟩ := h
  obtain ⟨y,rfl⟩ := Thread.map_surj s.q.h s.q_surj_obj s.q_h_surjective y
  have H : Same ((y.map (s.actPi f).h).map (s.over A).q.h) (x.map (s.over A).q.h) := by
    change Same (y.map ((s.actPi f).h ⋙ (s.over A).q.h)) _
    rw [← Strict.comp_h,← act_q, Strict.comp_h]
    exact k
  let : CountableInterFilter (s.over A).l := inferInstanceAs (CountableInterFilter s.l)
  refine ((s.over A).reflect_same _ _ H).mono fun i h => ⟨y.map (s.p i).h,?_⟩
  have e : (f i).comp (s.p i) = ((s.over A).p i).comp (s.actPi f) := rfl
  change Same (y.map ((s.p i).h ⋙ (f i).h)) _
  rw [← Strict.comp_h,e,Strict.comp_h]
  exact h

abbrev cst (D : DGCat.{0}) : GermFamily := s.over (fun _ => D)

def diagPi (D : DGCat.{0}) : Strict D (s.cst D).P :=
  Strict.pi fun _ => .id D

def diagonal (D : DGCat.{0}) : Strict D (s.cst D).cat :=
  (s.cst D).q.comp (s.diagPi D)

theorem transfer_const {D : DGCat.{0}} (f : ∀ i, Strict (s.C i) D)
    (x : Thread a b D.Obj)
    (h : (x.map (s.diagonal D).h).Lifts (s.act f).h) :
    ∀ᶠ i in s.l, x.Lifts (f i).h := by
  rw [diagonal,Strict.comp_h] at h
  refine (s.transfer f (x.map (s.diagPi D).h) h).mono fun i k => ?_
  change (x.map ((s.diagPi D).h ⋙ ((s.cst D).p i).h)).Lifts _ at k
  rw [← Strict.comp_h,show ((s.cst D).p i).comp (s.diagPi D) = .id D from rfl,
    Strict.id_h] at k
  exact k

end GermFamily

end OAI.NumberTheory.Langlands.DG
