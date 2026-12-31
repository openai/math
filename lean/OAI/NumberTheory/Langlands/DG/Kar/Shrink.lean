module

public import OAI.NumberTheory.Langlands.DG.Kar.Stable
public import OAI.NumberTheory.Langlands.DG.Kar.Retract
public import OAI.NumberTheory.Langlands.DG.DGShrink
public import OAI.NumberTheory.Langlands.DG.DGCat.RestrictStable
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.TriCat.StableImage

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Kar

open CategoryTheory Limits


variable {D : DGCat} [Stable D] {p : D.Obj → Prop}

/-- Shrink a stable essentially small predicate with exact representatives. -/
lemma shrink (s : D.triCat.Stable p) {I : Type} (W : I → D.Obj)
    (inW : ∀ i, p (W i)) (cover : ∀ X, p X → ∃ i, Nonempty (W i ≅ X)) :
    ∃ (J : Type) (Z : J → D.Obj), Stable (D.reindex Z) ∧
      (∀ i, ∃ j, Z j = W i) ∧ ∀ X, (D.reindexι Z).h.essImage X ↔ p X := by
  obtain ⟨J,Y,t,r⟩ := D.exists_small W
  let Z : {j : J // p (Y j)} → D.Obj := fun j => Y j.1
  have hit i : ∃ j, Z j = W i := by
    obtain ⟨j,e⟩ := r i
    exact ⟨⟨j,e.symm ▸ inW i⟩,e⟩
  refine ⟨_,Z, (D.reindex Y).stable_restrict (s.comap (D.reindexι Y).exact), hit, ?_⟩
  intro X
  constructor
  · rintro ⟨j,⟨e⟩⟩
    exact s.via_iso e j.2
  · intro h
    obtain ⟨i,e⟩ := cover X h
    obtain ⟨j,w⟩ := hit i
    rw [← w] at e
    exact ⟨j,e⟩

variable {C : DGCat.{0}}


variable (F : Strict C D)

omit [Stable D] in
lemma factor (f : F.QFF) {I : Type} (Z : I → D.Obj) (h : ∀ X, ∃ i, Z i = F.obj X) :
    ∃ i : Strict C (D.reindex Z), i.QFF ∧ ∀ X, Z (i.obj X) = F.obj X := by
  choose j e using h
  have : ∃ i : Strict C (D.reindex (Z ∘ j)), i.QFF ∧ ∀ X, (Z ∘ j) (i.obj X) = F.obj X := by
    rw [show Z ∘ j = F.obj from funext e]
    exact ⟨⟨id,F.map,F.map_id,F.map_comp⟩,f, fun X => rfl⟩
  obtain ⟨i,q,w⟩ := this
  exact ⟨((D.reindex Z).reindexι j).comp i,q,w⟩

omit [Stable D] in
lemma reduce {X} (x : closure F.h.essImage X) :
    ∃ A, Nonempty (Retract X (F.obj A)) := by
  obtain ⟨_,⟨r⟩,_,⟨e⟩⟩ := x
  exact ⟨_,⟨r.trans e.symm.retract⟩⟩

variable [IsIdempotentComplete D.Obj]


omit [Stable D] in
lemma set :
    ∃ (I : Type) (W : I → D.Obj), (∀ X, ∃ i, W i = F.obj X) ∧
      (∀ i, closure F.h.essImage (W i)) ∧
      (∀ X, closure F.h.essImage X → ∃ i, Nonempty (W i ≅ X)) := by
  let P := Σ X, {p : F.obj X ⟶ F.obj X // p ≫ p = p}
  have get (i : P) : ∃ Y, ∃ r : Retract Y (F.obj i.1), projector r = i.2.1 := by
    obtain ⟨_,_,_,e,u⟩ := IsIdempotentComplete.idempotents_split _ _ i.2.2
    exact ⟨_,⟨_,_,e⟩,u⟩
  choose W r e using get
  refine ⟨_,Sum.elim F.obj W,fun X => ⟨.inl _,rfl⟩, ?_, ?_⟩
  · rintro (X|i)
    · exact mem (show F.h.essImage (F.obj X) from ⟨X,⟨.refl _⟩⟩)
    · exact ⟨_,⟨r i⟩,i.1,⟨.refl _⟩⟩
  · intro X x
    obtain ⟨A,⟨s⟩⟩ := reduce F x
    exact ⟨.inr _, of_eq (r ⟨A,_,idem s⟩) s (e _)⟩


lemma exists_of_embed [Stable C] (f : F.QFF) :
    ∃ E, ∃ i : Strict C E, Completion i := by
  have := f.full
  obtain ⟨_,W,h,w,c⟩ := set F
  obtain ⟨_,Z,s,z,u⟩ := shrink (stable F.exact.stable_essImage) W w c
  obtain ⟨i,q,e⟩ := factor F f Z (by
    intro X; obtain ⟨j,t⟩ := h X; rw [← t]; exact z j)
  have := (D.reindex_qff Z).full
  have := (D.reindex_qff Z).faithful
  have m (Y : (D.reindex Z).Obj) := (u _).mp ⟨Y,⟨.refl _⟩⟩
  refine ⟨_,i,s,complete (D.reindexι Z).h ?_,q, ?_⟩
  · intro X _ r
    obtain ⟨V,⟨r'⟩,h⟩ := m X
    exact (u _).mpr ⟨V,⟨r.trans r'⟩,h⟩
  · intro Y
    obtain ⟨X,r⟩ := reduce F (m Y)
    rw [← e] at r
    exact ⟨X,pullback (D.reindexι Z).h r.some⟩


end Kar
end OAI.NumberTheory.Langlands.DG
