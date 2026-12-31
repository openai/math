module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Cloth

/-!
# The exposed fringe of a cloth
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open Probability.Langlands.Cov EN

variable {I C R J : Type} {n : R → ℕ}

/-- Regard a marker block as a tag block. -/
def Block.toTag (a : Block (Marker.shape (J := J) n) I) :
    Block (Tag.shape (J := J) n) I := ⟨.showM a.kind, a.emb⟩

namespace Stack

variable (S : Stack (Marker.shape (J := J) n) I)

def toTag : Stack (Tag.shape (J := J) n) I where
  blocks := {a | ∃ b ∈ S, b.toTag = a}
  uniq := by
    rintro _ _ ⟨a,h,rfl⟩ ⟨b,g,rfl⟩ _ _ e
    exact congrArg _ (S.uniq h g e)
  cover i := by
    obtain ⟨a,h,x,rfl⟩ := S.cover i
    exact ⟨_,⟨a,h,rfl⟩,x,rfl⟩

abbrev fringe := Layout.inner S.toTag

lemma fringe_has {a} (h : a ∈ S) : S.fringe.Has (.showM a.kind) a.emb :=
  ⟨_,⟨a,h,rfl⟩,rfl⟩

lemma fringe_covers (i : I) : ∃ m p, S.fringe.Has (.showM m) p ∧ ∃ j, p j = i := by
  obtain ⟨a,h,x,rfl⟩ := S.cover i
  exact ⟨_,_,S.fringe_has h,x,rfl⟩

variable [∀ r, NeZero (n r)]

lemma toTag_sum (T : Stack (Marker.shape (J := J) n) C) :
    (S.sum T).toTag = S.toTag.sum T.toTag := by
  apply eq_of_subset
  rintro _ ⟨_,(⟨a,h,rfl⟩ | ⟨a,h,rfl⟩),rfl⟩
  · exact .inl ⟨_,⟨a,h,rfl⟩,rfl⟩
  · exact .inr ⟨_,⟨a,h,rfl⟩,rfl⟩

lemma toTag_reindex (e : I ≃ C) : (S.reindex e).toTag = S.toTag.reindex e := by
  apply eq_of_subset
  rintro _ ⟨_,⟨a,h,rfl⟩,rfl⟩
  exact ⟨_,⟨a,h,rfl⟩,rfl⟩

end Stack

variable [∀ r, NeZero (n r)] {W : ℕ → Type} [∀ k, Finite (W k)] [∀ k, CommRing (W k)] {g : Ground}
    {c : Cloth g (Tag.shape (J := J) n) W}

/-- Marker-level shuttle of the cloth. -/
def Cloth.Law.shuttle (H : c.Law) (k : ℕ) :
    Shuttle (Marker.shape (J := J) n) (W k) (g.G k) where
  weave S := c.weave S.fringe k
  split S T Q R := by
    unfold Stack.fringe
    rw [Stack.toTag_sum]
    exact (Atelier.shuttle (H.sound k)).split ..
  reindex S Q e := by
    unfold Stack.fringe
    rw [Stack.toTag_reindex]
    exact (Atelier.shuttle (H.sound k)).reindex ..
  neg S Q := (Atelier.shuttle (H.sound k)).neg S.toTag Q


end OAI.NumberTheory.Langlands.BlochKato.Cal
