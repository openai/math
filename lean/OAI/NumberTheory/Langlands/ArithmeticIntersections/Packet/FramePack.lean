module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FreeCover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Supports.FrameSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FrameSum.FrameRank

/-!
# Complementary slices and packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Ivl

/-- A complement identifies with the corresponding quotient. -/
theorem compl_iso {S : PP Mat} {I J Q : Ivl S} (j : J.IsSub I) (q : Q.IsQuot I)
    (d : Q.lo ⊓ J.hi = I.lo) (f : Q.lo ⊔ J.hi = I.hi) :
    (J.ident ≫ₖ Q.ident).Iso J Q := by
  refine (j.incl.seq q.proj).iso ?_ ?_
  · rw [Cut.ker_seq, rev_ident, ker_ident, image_ident,
      j.clamp q.within.has_lo, d, j.lo_eq]
  · rw [Cut.ran_seq, ran_ident, image_ident, q.clamp j.within.has_hi,
      sup_comm, f, q.hi_eq]

variable {A : Type} [CommRing A] [LinearOrder A] {S : MobilePP A}

theorem unit_section {s : Set Wire} {I : Ivl S} {X : Cut S}
    (q : I.IsQuot Ivl.unit) (d : Disjoint I.lo X) (f : I.lo ⊔ X = Cut.unit)
    (i : Supports s I) (x : Supports s X) :
    ∃ R : Cut S, R.Hom I Ivl.unit ∧ Supports s R ∧ R.ran = X ∧
      R ≫ₖ I.ident = I.ident := by
  have j : X.ivl.IsSub Ivl.unit := ⟨rfl, le_sup_right.trans f.le⟩
  have k := compl_iso j q d.eq_bot f
  refine ⟨_, k.rev_hom.seq j.incl,
    (x.ivlI.identK.seqK i.identK).revK.seqK x.ivlI.identK, ?_, ?_⟩
  · rw [Cut.ran_seq, k.rev.ran, (hom_ident _).rel.image_hi]
    simp
  · rw [Cut.seq_assoc, k.rev_seq_self]

theorem unit_freeRetract {s : Set Wire} {I : Ivl S} {X : Cut S}
    (q : I.IsQuot Ivl.unit) (d : Disjoint I.lo X) (f : I.lo ⊔ X = Cut.unit)
    (i : Supports s I) (x : Supports s X) :
    I.FreeRetract s := by
  obtain ⟨R, a, b, _, e⟩ := unit_section q d f i x
  exact ⟨_, _, ⟨q.proj, i.identK⟩, ⟨a, b⟩, e⟩

end Ivl

namespace FrameSum

open Finset
variable {S : MobilePP ℝ} {κ η : Type} [Fintype κ] [Nonempty κ] [Fintype η] [Nonempty η]

/-- Pack intervals into the unit by choosing a slice for each component. -/
theorem pack {s : Set Wire} {J : κ → Ivl S} {K : κ → η → Ivl S}
    {F : κ → FrameSum S η}
    (frame : ∀ i, (F i).Good (J i) (K i)) (q : ∀ i j, (K i j).IsQuot Ivl.unit)
    (fj : ∀ i, Supports s (J i)) (fk : ∀ i j, Supports s (K i j))
    (ff : ∀ i, Supports s (F i))
    {X : κ → η → Cut S}
    (x : ∀ i j, Disjoint (K i j).lo (X i j) ∧ (K i j).lo ⊔ X i j = Cut.unit ∧
      Supports s (X i j))
    (full : (univ.sup fun i => univ.sup (X i)) = Cut.unit)
    (rank : ∑ i, (J i).rk ≤ (Ivl.unit : Ivl S).rk) :
    ∃ G : FrameSum S κ, G.Good Ivl.unit J ∧ Supports s G := by
  choose R a b r _ using fun i j =>
    Ivl.unit_section (q i j) (x i j).1 (x i j).2.1 (fk i j) (x i j).2.2
  refine ⟨_, good_ofInc (fun i => (frame i).hom_fold (a i)) ?_ rank,
    Supports.frame_ofInc fj (fun i => (ff i).foldK (b i))⟩
  refine Eq.trans ?_ full
  refine sup_congr rfl fun i _ =>
    ((frame i).ran_fold fun j => (a i j).rel).trans (sup_congr rfl fun j _ => r i j)

end FrameSum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
