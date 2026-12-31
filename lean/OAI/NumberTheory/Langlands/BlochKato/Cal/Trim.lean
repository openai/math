module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Shuttle
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Retagging and totalizing shuttles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab Probability.Langlands.Cov

variable {κ κ' : Type} {E : κ → Type} {I J : Type} (f : κ' → κ)

def Block.retag (a : Block (E ∘ f) I) : Block E I := ⟨f a.kind,a.emb⟩

namespace Stack

def retag (S : Stack (E ∘ f) I) : Stack E I where
  blocks := (Block.retag f) '' S.blocks
  uniq := by
    rintro _ _ ⟨a,h,rfl⟩ ⟨b,h',rfl⟩ x y e
    exact congrArg _ (S.uniq h h' e)
  cover i := by
    obtain ⟨a,h,x,e⟩ := S.cover i
    exact ⟨_,⟨a,h,rfl⟩,x,e⟩

lemma retag_sum (S : Stack (E ∘ f) I) (T : Stack (E ∘ f) J) :
    (S.sum T).retag f = (S.retag f).sum (T.retag f) := by
  apply ext
  intro a
  constructor
  · rintro ⟨_,(⟨b,h,rfl⟩|⟨b,h,rfl⟩),rfl⟩
    · exact Or.inl ⟨_,⟨b,h,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨b,h,rfl⟩,rfl⟩
  · rintro (⟨_,⟨b,h,rfl⟩,rfl⟩|⟨_,⟨b,h,rfl⟩,rfl⟩)
    · exact ⟨_,Or.inl ⟨b,h,rfl⟩,rfl⟩
    · exact ⟨_,Or.inr ⟨b,h,rfl⟩,rfl⟩

lemma retag_reindex (S : Stack (E ∘ f) I) (e : I ≃ J) :
    (S.reindex e).retag f = (S.retag f).reindex e := by
  apply ext
  intro a
  constructor <;> rintro ⟨_,⟨b,h,rfl⟩,rfl⟩ <;> exact ⟨_,⟨b,h,rfl⟩,rfl⟩

lemma retag_single (k : κ') :
    (single (E ∘ f) k).retag f = single E (f k) := by
  apply ext
  intro a
  constructor
  · rintro ⟨_,rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨_,rfl,rfl⟩

end Stack

namespace Shuttle

variable {W : Type} [CommRing W] [Finite W] {G : Geo finiteKit}

def trim (c : Shuttle E W G) : Shuttle (E ∘ f) W G where
  weave S Q := c (S.retag f) Q
  split _ _ _ _ := by rw [Stack.retag_sum, c.split]
  reindex _ _ _ := by rw [Stack.retag_reindex, c.reindex]
  neg S := c.neg (S.retag f)

lemma trim_apply (c : Shuttle E W G) [Fintype I] (S : Stack (E ∘ f) I) (Q : Point I) :
    c.trim f S Q = c (S.retag f) Q := rfl

instance : Nonempty (Shuttle E W G) :=
  ⟨{ weave := fun _ _ => 0
     split := by intros; rw [zero_tens_zero,push_zero]
     reindex := fun _ _ _ => (G.act_zero _).symm
     neg := fun _ _ => G.act_zero _ }⟩

end Shuttle

end OAI.NumberTheory.Langlands.BlochKato.Cal
