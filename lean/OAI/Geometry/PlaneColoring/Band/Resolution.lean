module

/-!
# Scalar rule for the Tube resolution proof

Used when splitting one small-domain variable (the pivot).
The remaining fields and the recursion are handled
by the Claim proof certificate.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Band.Resolution

abbrev Val := BitVec 7
abbrev Mask := BitVec 128

/-- Effective coverage by a child. If it specifies the pivot
literal, just a singleton. If wildcard, use its mask. -/
def cover (m : Mask) (v : Val) : Mask :=
  if v = BitVec.allOnes 7 then m else BitVec.twoPow 128 v.toNat

def Hit (m : Mask) (v x : Val) : Prop :=
  (v = BitVec.allOnes 7 ∨ x = v) ∧
    (¬ v = BitVec.allOnes 7 ∨ m.getLsbD x.toNat = true)

theorem hit_of {m : Mask} {v x : Val} (h : (cover m v).getLsbD x.toNat = true) : Hit m v x := by
  unfold cover at h
  split at h
  · exact ⟨.inl ‹_›, .inr h⟩
  · rw [BitVec.getLsbD_twoPow, Bool.and_eq_true] at h
    have e := of_decide_eq_true h.2
    exact ⟨.inr (BitVec.eq_of_toNat_eq e.symm), .inl ‹_›⟩

/--
The predicate premise
is just to put the lemma into Claim rule format.
-/
theorem mask {K : Type} (P : K → Prop) (k : K) (x : Val)
    (p l : Mask) (v : Val) (r : Mask) (w : Val) :
    P k →
    p &&& (cover l v ||| cover r w) = p →
    (p = BitVec.allOnes 128 ∨ p.getLsbD x.toNat = true) →
    Hit l v x ∨ Hit r w x := by
  intro _ h hx
  have hy : p.getLsbD x.toNat = true := by
    rcases hx with e | e
    · rw [e, BitVec.getLsbD_allOnes]
      exact decide_eq_true x.isLt
    · exact e
  rw [← h, BitVec.getLsbD_and, Bool.and_eq_true,
    BitVec.getLsbD_or, Bool.or_eq_true] at hy
  exact hy.2.imp hit_of hit_of

end OAI.Geometry.PlaneColoring.Band.Resolution
