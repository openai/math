module

public import OAI.NumberTheory.Langlands.BUP.Map

/-!
# Hitting a designated region in the samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory Limits Filter DG

variable {I : Type} {U : UFrame I} {C D : I → DGCat.{0}}
variable [∀ i, Stable (C i)] [∀ i, Stable (D i)]

/-- Has representatives in the designated region, almost everywhere. -/
def Wakes (K : BUP U C) (s : ∀ i, Set (C i).Obj) (X : K.cat.Obj) : Prop :=
  ∃ x : K.pre.Obj, Nonempty (X ≅ K.ob x) ∧ ∀ᶠ i in U.f, x.1 i ∈ s i

variable {K : BUP U C} {L : BUP U D} {s : ∀ i, Set (C i).Obj} {t : ∀ i, Set (D i).Obj}

lemma Wakes.iso {X Y} (w : K.Wakes s X) (e : X ≅ Y) : K.Wakes s Y := by
  obtain ⟨x,⟨i⟩,h⟩ := w
  exact ⟨x,⟨e.symm ≪≫ i⟩,h⟩

private def comm {A B A' B' : DGCat.{0}} {f : A ⟶ B} {f' : A' ⟶ B'}
    {a : A ⟶ A'} {b : B ⟶ B'} (w : f ≫ b = a ≫ f') (x : A.Obj) :
    b.obj (f.obj x) ≅ f'.obj (a.obj x) :=
  (DMap.objComp f b x).symm ≪≫ eqToIso (congrArg (fun k => k.obj x) w)
    ≪≫ DMap.objComp a f' x

variable {f : ∀ i, C i ⟶ D i} {F : K.cat ⟶ L.cat}

lemma Wakes.via {X} (w : K.Wakes s X) (v : K.Via L id f F)
    (h : ∀ᶠ i in U.f, ∀ x ∈ s i, ∀ y, ((f i).obj x ≅ y) → y ∈ t i) :
    L.Wakes t (F.obj X) := by
  obtain ⟨g, termwise, sq⟩ := v
  obtain ⟨x,⟨e⟩,wx⟩ := w
  refine ⟨g.obj x, ⟨?_⟩, ?_⟩
  · exact F.h.mapIso (e ≪≫ (DMap.objMk K.q _).symm) ≪≫
      comm sq.symm x ≪≫ DMap.objMk L.q _
  · filter_upwards [wx, h] with i wi hi
    apply hi _ wi
    exact (f i).h.mapIso (((K.eval i).hArr).app x).symm ≪≫
      comm (termwise i).symm x ≪≫ ((L.eval i).hArr).app _

variable {A B : DGCat.{0}} {a : A ⟶ K.cat} {b : B ⟶ L.cat} {f' : A ⟶ B}

lemma Wakes.cross {X} (w : K.Wakes s (a.obj X)) (v : K.Via L id f F)
    (sq : CommSq a f' F b)
    (h : ∀ᶠ i in U.f, ∀ x ∈ s i, ∀ y, ((f i).obj x ≅ y) → y ∈ t i) :
    L.Wakes t (b.obj (f'.obj X)) :=
  (w.via v h).iso (comm sq.w X)

end OAI.NumberTheory.Langlands.BUP
