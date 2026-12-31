module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSumAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameCoord
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports

/-!
# Unit probes and free retractions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A}

namespace Ivl

/-- A jointly epic family of n unit probes and a jointly monic family of n dual probes,
on the specified names. -/
def FreeCover (I : Ivl S) (n : ℕ) (s : Set Wire) : Prop :=
  ∃ i p : Fin n → Cut S, (∀ k, (i k).Hom Ivl.unit I ∧ Supports s (i k)) ∧
    (∀ k, (p k).Hom I Ivl.unit ∧ Supports s (p k)) ∧
    (Finset.univ.sup fun k => (i k).ran) = I.hi ∧
    ∀ X, (∀ k, X ≤ (p k).ker) → X ≤ I.lo

/-- A retraction of the unit onto I, both maps supported on s. -/
def FreeRetract (I : Ivl S) (s : Set Wire) : Prop :=
  ∃ i p : Cut S, (i.Hom Ivl.unit I ∧ Supports s i) ∧
    (p.Hom I Ivl.unit ∧ Supports s p) ∧ p ≫ₖ i = I.ident

end Ivl

namespace FrameSum.Good

theorem freeRetract {κ : Type} [Fintype κ] {F : FrameSum S κ} {J : κ → Ivl S} {s : Set Wire}
    (h : F.Good Ivl.unit J) (t : Supports s F) (k : κ) :
    (J k).FreeRetract s :=
  ⟨_, _, ⟨h.proj_hom k, t.frameProj k⟩, ⟨h.inc_hom k, t.frameInc k⟩, h.inc_proj k⟩

theorem freeCover {n : ℕ} [NeZero n] {F : FrameSum S (Fin n)} {I : Ivl S}
    {J : Fin n → Ivl S} {s : Set Wire}
    (h : F.Good I J) (t : Supports s F) (r : ∀ k, (J k).FreeRetract s) :
    I.FreeCover n s := by
  choose i p hi hp e using r
  refine ⟨_, _, (fun k => ⟨(hi k).1.seq (h.inc_hom k),
    (hi k).2.seqK (t.frameInc k)⟩), (fun k => ⟨(h.proj_hom k).seq (hp k).1,
    (t.frameProj k).seqK (hp k).2⟩), ?_, ?_⟩
  · rw [← h.full]
    refine Finset.sup_congr rfl fun k _ => ?_
    rw [Cut.ran_seq, (hi k).1.rel.ran_of_inverse (e k), (h.inc_hom k).rel.image_hi]
  · intro X u x hx
    have a : F.Coord x 0 := by
      intro k
      have g := (u k).trans (Cut.ker_le_seq _ (i k))
      rw [Cut.seq_assoc, e, (h.proj_hom k).rel.seq_ident] at g
      exact g hx
    simpa using h.coord_unique_left a F.coord_zero

end FrameSum.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
