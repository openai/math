module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutCore

/-!
# Reindexing coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {a b : Mat}

namespace Frame

/-- Move a frame by an injection on keys. -/
def rekey (φ : Key ↪ Key) (e : Frame a) : Frame a := ⟨e.emb.trans φ⟩

@[simp] theorem rekey_apply (φ : Key ↪ Key) (e : Frame a) (i) :
    e.rekey φ i = φ (e i) := rfl

@[simp] theorem range_rekey (φ : Key ↪ Key) (e : Frame a) :
    (e.rekey φ).range = φ '' e.range :=
  Set.range_comp φ e

@[simp] theorem change_rekey (φ : Key ↪ Key) (e : Frame a) (f : Frame b) :
    (e.rekey φ).change (f.rekey φ) = e.change f := by
  apply Mat.ext
  intro i j
  classical
  simp only [change, Mat.get_of, rekey_apply, φ.injective.eq_iff]

theorem rekey_pair {φ : Key ↪ Key}
    (h : ∀ i k, φ (Key.pushBit i k) = Key.pushBit i (φ k))
    (e : Frame a) (f : Frame b) :
    (e.pair f).rekey φ = (e.rekey φ).pair (f.rekey φ) := by
  apply Frame.ext; intro k; cases k using Mat.bipCases <;> exact h ..

end Frame

namespace Cut

variable {S T : PP Mat}

/-- Move coordinates by an injection on keys. -/
def rekey (φ : Key ↪ Key) : Cut S → Cut S :=
  lift fun e p => place (e.rekey φ) p

@[simp] theorem rekey_place (φ : Key ↪ Key) (e : Frame a) (p : S.pred a) :
    rekey φ (place e p) = place (e.rekey φ) p := by
  rw [rekey, lift_place]
  intro a b e f h p
  dsimp only
  rw [← Frame.change_rekey φ e f]
  exact place_expand (by simpa using Set.image_mono (f := φ) h) p

@[simp] theorem rekey_le_rekey {φ : Key ↪ Key} {X Y : Cut S} :
    rekey φ X ≤ rekey φ Y ↔ X ≤ Y := by
  obtain ⟨a, e, p, q, rfl, rfl⟩ := exists_joint X Y
  rw [rekey_place, rekey_place, place_le_place, place_le_place]

theorem rekey_map (φ : Key ↪ Key) (F : S.Hom T) (X : Cut S) :
    rekey φ (X.map F) = (rekey φ X).map F := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
