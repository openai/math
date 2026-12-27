module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Tags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Pieces

/-!
# Fresh grading for normalizations

We may embed the clone system and carry along coverage of all labels.
We do this into a fresh grading, rich enough for all normalizing
factors needed at this stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject

namespace BSD.P2.Clone
open SharedCat Gauss

universe u

variable {C D D' : TensorCat.{u}}

section Embed
variable (e : TensorEmb D D')

private abbrev move (a : Card C D) : Card C D' where
  x := a.x
  y := e.F.obj a.y
  tag U V := ∃ T, a.tag U T ∧ V = T.fmap e.F

open Functor.Monoidal

private lemma moveValid (W : World C D) :
    Valid (fun a' => ∃ a, W.keeps a ∧ a' = move e a) where
  reads := by
    have l : e.F.LenPres := e.len_obj
    have := e.F.additive_of_preserves_binary_products
    rintro _ ⟨a,h,rfl⟩
    obtain ⟨R,r,top,t⟩ := W.reads h
    refine ⟨fun U V => ∃ T, R U T ∧ V = T.fmap e.F, ?_, ⟨_, top, (fmap_top ..).symm⟩, ?_⟩
    · constructor
      · exact ⟨_,r.bot,(fmap_bot ..).symm⟩
      · rintro _ _ _ _ ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
        exact ⟨_,r.inf u v,(fmap_inf ..).symm⟩
      · rintro _ _ _ _ ⟨_,u,rfl⟩ ⟨_,v,rfl⟩
        exact ⟨_,r.sup u v,(fmap_sup ..).symm⟩
      · rintro _ _ ⟨_,u,rfl⟩
        exact (r.size_eq u).trans (l.size_fmap _).symm
    · rintro _ _ ⟨_,u,rfl⟩
      exact ⟨_,t u,rfl⟩
  tensor := by
    rintro _ _ ⟨a,h,rfl⟩ ⟨b,k,rfl⟩
    refine ⟨_, ⟨_,W.tensor h k,rfl⟩, Iso.refl _, μIso e.F _ _, ?_⟩
    rintro _ _ (⟨_,_,⟨_,t,rfl⟩,rfl,rfl⟩|⟨_,_,⟨_,t,rfl⟩,rfl,rfl⟩) <;>
      rw [Iso.refl_hom, push_id]
    · refine ⟨_, Card.tag_left b t, ?_⟩
      rw [fmap_tensor,fmap_top]
      rfl
    · refine ⟨_, Card.tag_right a t, ?_⟩
      rw [fmap_tensor,fmap_top]
      rfl

end Embed

namespace Desk

/-- Degree and positive weight. Degree lets us place the factor in
degree one even when its weight is one. -/
private def weights : Multiplicative (ℕ × Additive NNRealˣ) →* NNRealˣ where
  toFun i := Additive.toMul i.toAdd.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Promote to a freshly graded clone system, supplying an extra factor
of any given length in that grading. -/
theorem promote (d : Desk C) :
    ∃ d' : Desk C, (∀ x L, d.Covers x L → d'.Covers x L) ∧
      ∀ z : C, ∃ w : d'.D, len z = len w := by
  let D' := TensorCat.of (Pieces weights d.D)
  let e : TensorEmb d.D D' := {
    F := Pieces.embed weights d.D
    len_obj := Pieces.embed_lenPres weights d.D
  }
  have g : Gaussian D' := d.gaussian.pieces weights
  refine ⟨⟨D',g,(moveValid e d.world).world⟩, ?_, ?_⟩
  · rintro x L ⟨y,T,k,t⟩
    refine ⟨_,_,(moveValid e d.world).keeps ⟨_,k,rfl⟩, fun U u => ?_⟩
    obtain ⟨_,v⟩ := t _ u
    exact ⟨_,_,v,rfl⟩
  · intro z
    change ∃ w : D', len z = len w
    rcases (len_nonneg z).eq_or_lt with h|h
    · exact ⟨_,h.symm.trans len_zero.symm⟩
    · exact ⟨_, (Pieces.len_twist weights d.D (1,Pieces.gradeOf h)).symm⟩

end Desk

end BSD.P2.Clone

end OAI.NumberTheory.BirchSwinnertonDyer
