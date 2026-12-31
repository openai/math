module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore

/-!
# The slide principle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}

/-- Slide a divisor factor across a test. The idea is to slide it
to the opposite axis of a seam. This law combines the naturality,
addition commutativity, and positive difference arguments
in P1 stabilization:divisor-theorem. -/
def Slide (A : Slots G ι S) : Prop :=
  ∀ ⦃D E : A.Divisor⦄ ⦃P Q R a b⦄, D.Rep P Q a → A.Horizontal Q R b →
    E.deg < Q.width → D.deg < R.width →
    (E P ≤ (a ≫ₖ b).ker ↔ b.image (E Q) ≤ D R)

namespace Slide

variable {P Q R T : Chart G ι} {a b : Cut S}

lemma positive [Nonempty ι] [A.DetectionLaws] (s : A.Slide) (h : A.Scene)
    (D : A.Divisor) (ha : A.Horizontal Q R a)
    (hq : D.deg < Q.width) (hr : D.deg < R.width) :
    a.image (D Q) ≤ D R := by
  obtain ⟨P,hp⟩ := Chart.exists_width G ι (Q.width + D.deg)
  obtain ⟨b,hb⟩ := D.exists_rep_to h (P := P)
    (by rw [hp,add_sub_cancel_right]) (D.nonneg.trans_lt hq)
  rw [← s hb ha hq hr, ← hb.ker]
  exact Cut.ker_le_seq ..

variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

/-- Naturality for horizontal arrows (all widths). -/
lemma natural (s : A.Slide) (D : A.Divisor) (ha : A.Horizontal Q R a) :
    a.image (D Q) ≤ D R := by
  rcases le_or_gt R.width D.deg with hr|hr
  · rw [D.full hr]; exact (ha.hom.rel.has_image _).2
  rcases lt_or_ge D.deg Q.width with hq|hq
  · exact s.positive h D ha hq hr
  obtain ⟨P,hp⟩ := Chart.exists_width G ι (D.deg + 1)
  have hp' : D.deg < P.width := by linarith
  obtain ⟨b,hb,e⟩ := D.exists_good h (hq.trans hp'.le)
  rw [← e,← Cut.image_seq]
  exact s.positive h D (hb.horizontal.seq ha) hp' hr

end Slide
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
