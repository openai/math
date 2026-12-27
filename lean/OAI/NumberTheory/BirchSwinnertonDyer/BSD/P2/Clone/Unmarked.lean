module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Tags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mul

/-!
# Unmarked factors

A world keeps every pair of objects with equal length and no tags.
Thus preservation when tensoring labels with any such factors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Subobject

namespace BSD.P2.Clone
open SharedCat Gauss

universe u

variable {C D : TensorCat.{u}} {x : C} {y : D}

lemma World.unmarked (W : World C D) (h : len x = len y) :
    W.keeps ⟨x,y,fun _ _ => False⟩ := by
  apply W.saturate
  intro z hz
  obtain ⟨R,r,top,t⟩ := hz.1
  refine ⟨fun S T => ∃ U V, R U V ∧ S = (⊤ : Subobject x).tensor U ∧ T = (⊤ : Subobject y).tensor V,
    ?_, ?_, ?_⟩
  · constructor
    · exact ⟨_,_,r.bot,(tensor_bot _ _).symm,(tensor_bot _ _).symm⟩
    · rintro _ _ _ _ ⟨_,_,u,rfl,rfl⟩ ⟨_,_,v,rfl,rfl⟩
      exact ⟨_,_,r.inf u v,(tensor_inf ..).symm,(tensor_inf ..).symm⟩
    · rintro _ _ _ _ ⟨_,_,u,rfl,rfl⟩ ⟨_,_,v,rfl,rfl⟩
      exact ⟨_,_,r.sup u v,(tensor_sup ..).symm,(tensor_sup ..).symm⟩
    · rintro _ _ ⟨_,_,u,rfl,rfl⟩
      rw [size_tensor,size_tensor,size_top,size_top,h,r.size_eq u]
  · exact ⟨_,_,top,(tensor_top_top ..).symm,(tensor_top_top ..).symm⟩
  · rintro _ _ (⟨_,_,f,_⟩|⟨_,_,u,rfl,rfl⟩)
    · exact False.elim f
    · exact ⟨_,_,t u,rfl,rfl⟩

lemma Desk.Covers.tensor {d : Desk C} {L} (h : d.Covers x L) {z : C}
    (hz : ∃ w : d.D, len z = len w) :
    d.Covers (x ⊗ z) (fun S => ∃ U, L U ∧ S = U.tensor (⊤ : Subobject z)) := by
  obtain ⟨w,e⟩ := hz
  obtain ⟨_,_,k,t⟩ := h
  refine ⟨_,_,d.world.tensor k (d.world.unmarked e),?_⟩
  rintro _ ⟨_,u,rfl⟩
  obtain ⟨_,v⟩ := t _ u
  exact ⟨_,.inl ⟨_,_,v,rfl,rfl⟩⟩

end BSD.P2.Clone

end OAI.NumberTheory.BirchSwinnertonDyer
