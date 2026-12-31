module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Slide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor.DivisorSum

/-!
# Algebraic consequences of Slide
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots.Slide

open Divisor

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {D E : A.Divisor}
variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

variable (s : A.Slide)
include s

lemma commute_le (D E : A.Divisor) : D + E ≤ E + D := by
  obtain ⟨P,hp⟩ := Chart.exists_width G ι (D.deg + (D.deg + E.deg) + 1)
  obtain ⟨Q,R,a,b,ha,hb⟩ := exists_pair
    (show D.deg + E.deg < P.width by linarith [D.nonneg])
  have hq : (D + E).deg < Q.width := by rw [(composes h ..).deg]; linarith [ha.width]
  have hq' : (E + D).deg < Q.width := by rw [(composes h ..).deg]; linarith [ha.width]
  have hr : D.deg < R.width := by linarith [ha.width,hb.width]
  rw [le_iff h hq',(composes h ..).apply hb,
    ← hb.good.hom.image_le_iff ((D + E).has Q) (D.has R),
    ← s ha hb.good.horizontal hq hr]
  exact ((composes h ..).seq ha hb).ker.ge

lemma commute (D E : A.Divisor) : D + E = E + D :=
  le_antisymm (s.commute_le h ..) (s.commute_le h ..)

omit [Uncountable ι] [A.ArrowLaws] [A.DetectionLaws] in
lemma inv_factor (ha : D.Rep P Q a) (hb : A.Horizontal Q R b)
    (hc : E.Rep P R (a ≫ₖ b)) (hq : E.deg < Q.width) (hr : D.deg < R.width) :
    A.Inv Q b.ker where
  has := hb.hom.rel.has_ker
  image g u hu := by
    rw [Cut.smul_ker]
    have ha' := ha.smul_rep h.mobile g
    have hb' := hb.smul h.mobile g
    have hc' := hc.smul_rep h.mobile g
    rw [Cut.smul_seq] at hc'
    have t : E P ≤ (a ≫ₖ u ≫ₖ (g • b)).ker := by
      rw [s ha (hu.horizontal.seq hb') hq hr, Cut.image_seq,E.image h.mds hu]
      exact (s ha' hb' hq hr).mp hc'.ker.ge
    have le : u.image b.ker ≤ (g • b).ker := by
      rw [← Cut.seq_assoc, Cut.ker_seq,
        ← (ha.good.hom.seq hu.hom).image_le_iff (E.has _) hb'.hom.rel.has_ker,
        Cut.image_seq, ← hc.ker, (ha.good.epic h.mds).ker_seq_image hb.hom.rel] at t
      exact t
    apply Ivl.eq_of_le_of_size_ge (I := A.obj (g • Q)) le
    rw [hu.iso.size_image hb.hom.rel.has_ker, ← Cut.smul_ker,
      ← h.mobile.smul_obj,Ivl.size_def,Ivl.smul_lo,Cut.rk_smul,Cut.rk_smul,Ivl.size_def]

lemma difference (hle : D ≤ E) : ∃ F, E = D + F := by
  obtain ⟨P,hp⟩ := Chart.exists_width G ι (D.deg + E.deg + 1)
  have hp' : E.deg < P.width := by linarith [D.nonneg]
  obtain ⟨Q,a,ha⟩ := D.exists_rep (hle.1.trans_lt hp')
  obtain ⟨R,c,hc⟩ := E.exists_rep hp'
  obtain ⟨b,hb,rfl⟩ := (ha.good.ker_le h.toSeams hc.good.horizontal).mp
    (by rw [ha.ker,hc.ker]; exact hle.2 P)
  have hk := s.inv_factor h ha hb hc (by linarith [ha.width]) (by linarith [hc.width])
  have hb' := hc.good.right ha.good.horizontal hb
  obtain ⟨F,hf⟩ := hb'.exists_divisor h hc.pos hk
  exact ⟨F,ext_val h hp' (hc.ker.symm.trans ((composes h ..).seq ha hf).ker)⟩

lemma descend (hle : D ≤ E) (hq : D.deg < Q.width)
    (hp : Q.width - D.deg ≤ P.width - E.deg) :
    ∃ a, A.Good P Q a ∧ a.image (E P) = D Q := by
  obtain ⟨F,hf⟩ := s.difference h hle
  rw [s.commute h] at hf
  subst E
  have g := composes h F D
  rw [g.deg] at hp
  have hp' : F.deg < P.width := by linarith [D.nonneg]
  obtain ⟨R,a,ha⟩ := F.exists_rep hp'
  obtain ⟨b,hb,eb⟩ := D.exists_good h (show Q.width ≤ R.width by linarith [ha.width])
  exact ⟨_,ha.good.seq h hb,by rw [Cut.image_seq,g.image ha h.mds,eb]⟩

/-- All algebra laws follow from the meets. -/
lemma algebra (meet : ∀ D E : A.Divisor, ∃ F, IsGLB {D,E} F) :
    A.DivisorAlgebra where
  exists_slot := h.exists_slot
  strict := strictMono_deg h.mds
  least _ := least h.mds
  isSum := composes h
  comm := s.commute h
  assoc := assoc h
  cancel D E F := by rw [s.commute h E,s.commute h F,cancel h]
  diff := s.difference h
  meet D E := isGLB_inf (meet D E)

end Slots.Slide
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
