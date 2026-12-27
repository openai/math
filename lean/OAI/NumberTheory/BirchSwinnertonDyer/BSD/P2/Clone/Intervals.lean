module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Tags
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Intervals

Preservation under adjoining a common interval with the induced tags.
We use arbitrary mono/epi presentations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Subobject

namespace BSD.P2.Clone
open SharedCat Gauss

universe u

variable {C D : TensorCat.{u}} {x x' : C} {y y' : D}

/-!
We compute tests after restriction to an initial interval by pushing
back up: this has the effect, on both kinds of tagged cylinders, of
meeting the corresponding cylinder in the old test with the top-endpoint
cylinder.
-/

private lemma pull_cyl {z : C} (f : x' ⟶ x) [Mono f] (S : Subobject x) (U : Subobject z) :
    (S.pull f).tensor U = (S.tensor U).pull (f ▷ z) := by
  rw [← tensorHom_id, pull_tensor_mono, pull_id]

lemma World.mono (W : World C D) {tag} (h : W.keeps ⟨x,y,tag⟩)
    (f : x' ⟶ x) [Mono f] (g : y' ⟶ y) [Mono g]
    (he : tag (push f ⊤) (push g ⊤)) :
    W.keeps ⟨x',y',fun U V => ∃ S T, tag S T ∧ U = S.pull f ∧ V = T.pull g⟩ := by
  apply W.saturate
  intro z hz
  obtain ⟨R,r,_,t⟩ := hz.2 _ h
  have endpoint : R (push (f ▷ z.x) ⊤) (push (g ▷ z.y) ⊤) := by
    rw [← tensor_top_top x' z.x, ← tensor_top_top y' z.y,
      push_tensor_whiskerRight, push_tensor_whiskerRight]
    exact t (Card.tag_left _ he)
  refine ⟨fun U V => R (U.push (f ▷ _)) (V.push (g ▷ _)), ?_, endpoint, ?_⟩
  · constructor
    · rw [push_bot,push_bot]; exact r.bot
    · intros; rw [push_inf,push_inf]; apply r.inf <;> assumption
    · intros; rw [push_sup,push_sup]; apply r.sup <;> assumption
    · intro _ _ p
      simpa only [size_push_of_mono] using r.size_eq p
  · rw [push_top,push_top] at endpoint
    rintro _ _ (⟨_,_,⟨_,_,s,rfl,rfl⟩,rfl,rfl⟩|⟨_,_,s,rfl,rfl⟩)
    · rw [pull_cyl, pull_cyl, push_pull, push_pull]
      exact r.inf endpoint (t (Card.tag_left _ s))
    · rw [← pull_top f, ← pull_top g, pull_cyl, pull_cyl, push_pull, push_pull]
      exact r.inf endpoint (t (Card.tag_right _ s))

lemma Desk.Covers.mono {d : Desk C} {L} (h : d.Covers x L) (f : x' ⟶ x) [Mono f]
    (he : L (push f ⊤)) :
    d.Covers x' (fun U => ∃ S, L S ∧ U = S.pull f) := by
  obtain ⟨y,tag,k,t⟩ := h
  obtain ⟨B,b⟩ := t _ he
  refine ⟨_,_,d.world.mono k f B.arrow ?_, ?_⟩
  · rwa [push_arrow_top]
  · rintro _ ⟨_,s,rfl⟩
    obtain ⟨_,v⟩ := t _ s
    exact ⟨_,_,_,v,rfl,rfl⟩

/-! Dually for final intervals. -/

lemma World.epi (W : World C D) {tag} (h : W.keeps ⟨x,y,tag⟩)
    (f : x ⟶ x') [Epi f] (g : y ⟶ y') [Epi g]
    (he : tag (kernelSubobject f) (kernelSubobject g)) :
    W.keeps ⟨x',y',fun U V => ∃ S T, tag S T ∧ U = S.push f ∧ V = T.push g⟩ := by
  apply W.saturate
  intro z hz
  obtain ⟨R,r,top,t⟩ := hz.2 _ h
  have endpoint : R (kernelSubobject (f ▷ z.x)) (kernelSubobject (g ▷ z.y)) := by
    rw [kernel_whiskerRight,kernel_whiskerRight]
    exact t (Card.tag_left _ he)
  refine ⟨fun U V => R (U.pull (f ▷ _)) (V.pull (g ▷ _)), ?_, by simpa, ?_⟩
  · constructor
    · rw [pull_bot,pull_bot]; exact endpoint
    · intros; rw [pull_inf,pull_inf]; apply r.inf <;> assumption
    · intros; rw [pull_sup,pull_sup]; apply r.sup <;> assumption
    · intro _ _ p
      have e := r.size_eq p
      rw [size_pull, image_eq_top_iff.mpr inferInstance, top_inf_eq,
        size_pull, image_eq_top_iff.mpr inferInstance, top_inf_eq, r.size_eq endpoint] at e
      exact add_left_cancel e
  · rintro _ _ (⟨_,_,⟨_,_,s,rfl,rfl⟩,rfl,rfl⟩|⟨_,_,s,rfl,rfl⟩)
    · rw [← push_tensor_whiskerRight, ← push_tensor_whiskerRight, pull_push, pull_push]
      exact r.sup endpoint (t (Card.tag_left _ s))
    · have ef : push f ⊤ = ⊤ := by rw [push_top, image_eq_top_iff]; infer_instance
      have eg : push g ⊤ = ⊤ := by rw [push_top, image_eq_top_iff]; infer_instance
      rw [← ef, ← eg, ← push_tensor_whiskerRight, ← push_tensor_whiskerRight, pull_push, pull_push]
      exact r.sup endpoint (t (Card.tag_right _ s))

lemma Desk.Covers.epi {d : Desk C} {L} (h : d.Covers x L) (f : x ⟶ x') [Epi f]
    (he : L (kernelSubobject f)) :
    d.Covers x' (fun U => ∃ S, L S ∧ U = S.push f) := by
  obtain ⟨y,tag,k,t⟩ := h
  obtain ⟨B,b⟩ := t _ he
  refine ⟨_,_,d.world.epi k f B.proj ?_, ?_⟩
  · rwa [kernel_proj]
  · rintro _ ⟨_,s,rfl⟩
    obtain ⟨_,v⟩ := t _ s
    exact ⟨_,_,_,v,rfl,rfl⟩

end BSD.P2.Clone

end OAI.NumberTheory.BirchSwinnertonDyer
