module

public import OAI.NumberTheory.Langlands.DG.Kar.Completion.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Kar

open CategoryTheory Limits


variable {C D : Type*} [Category* C] [Category* D]

def projector {X Y : C} (r : Retract X Y) : Y ⟶ Y := r.r ≫ r.i

lemma idem {X Y : C} (r : Retract X Y) : projector r ≫ projector r = projector r := by
  simp [projector]

lemma projector_map {X Y : C} (r : Retract X Y) (F : C ⥤ D) :
    projector (r.map F) = F.map (projector r) := (F.map_comp ..).symm

lemma of_eq {X Y Z : C} (r : Retract X Y) (s : Retract Z Y)
    (e : projector r = projector s) : Nonempty (X ≅ Z) := by
  unfold projector at e
  exact ⟨⟨r.i ≫ s.r,s.i ≫ r.r,
    by simp [reassoc_of% e.symm],
    by simp [reassoc_of% e]⟩⟩

lemma ess [IsIdempotentComplete C] (F : C ⥤ D) [F.Full] [F.Faithful]
    {Y Z : D} (r : Retract Z Y) (h : F.essImage Y) : F.essImage Z := by
  obtain ⟨X,⟨e⟩⟩ := h
  let r := r.trans e.symm.retract
  obtain ⟨p,hp⟩ := F.map_surjective (projector r)
  obtain ⟨W,i,s,e,u⟩ := IsIdempotentComplete.idempotents_split X p
    (F.map_injective (by rw [F.map_comp,hp,idem]))
  exact ⟨_,of_eq ((⟨i,s,e⟩ : Retract ..).map F) r
    (by rw [projector_map,← hp]; exact congrArg _ u)⟩


lemma pullback (F : C ⥤ D) [F.Full] [F.Faithful]
    {X Y : C} (r : Retract (F.obj X) (F.obj Y)) :
    Nonempty (Retract X Y) :=
  ⟨⟨F.preimage r.i, F.preimage r.r, F.map_injective (by simp)⟩⟩

lemma complete (F : C ⥤ D) [F.Full] [F.Faithful] [IsIdempotentComplete D]
    (h : ∀ {X Y}, Retract Y (F.obj X) → F.essImage Y) :
    IsIdempotentComplete C := by
  constructor
  intro X p e
  obtain ⟨Y,i,s,v,u⟩ := IsIdempotentComplete.idempotents_split _ (F.map p)
    (by rw [← F.map_comp,e])
  obtain ⟨W,⟨w⟩⟩ := h ⟨i,s,v⟩
  exact ⟨W,F.preimage (w.hom ≫ i), F.preimage (s ≫ w.inv),
    F.map_injective (by simp [reassoc_of% v]),
    F.map_injective (by simp [u])⟩


end Kar
end OAI.NumberTheory.Langlands.DG
