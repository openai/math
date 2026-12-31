module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorMaker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotDivisor

/-!
# Addition of divisors via composition
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots.Divisor

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {D E : A.Divisor}
variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

omit [Uncountable ι] [A.ArrowLaws] in
lemma exists_val (D E : A.Divisor) (P : Chart G ι) :
    ∃ x, (P.width ≤ D.deg + E.deg → x = (A.obj P).hi) ∧
      (D.deg + E.deg < P.width → ∀ ⦃Q a⦄, D.Rep P Q a → x = a.rev.image (E Q)) := by
  rcases le_or_gt P.width (D.deg + E.deg) with hp|hp
  · exact ⟨_,fun _ => rfl,fun e => (hp.not_gt e).elim⟩
  obtain ⟨Q,a,ha⟩ := D.exists_rep (P := P) (by linarith [E.nonneg])
  refine ⟨a.rev.image (E Q),fun e => (hp.not_ge e).elim, ?_⟩
  intro _ R b hb
  obtain ⟨u,hu,rfl⟩ := ha.factor hb h
  rw [Cut.rev_seq,Cut.image_seq,E.image h.mds hu.rev]

omit h [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] in
lemma exists_pair (hp : D.deg + E.deg < P.width) :
    ∃ Q R a b, D.Rep P Q a ∧ E.Rep Q R b := by
  obtain ⟨Q,a,ha⟩ := D.exists_rep (P := P) (by linarith [E.nonneg])
  obtain ⟨R,b,hb⟩ := E.exists_rep (P := Q) (by linarith [ha.width])
  exact ⟨_,_,_,_,ha,hb⟩

lemma composes (D E : A.Divisor) : D.IsSum E (D + E) := by
  apply isSum_add
  choose W full eq using exists_val h D E
  have rep {P Q R a b} (ha : D.Rep P Q a) (hb : E.Rep Q R b) :
      A.Represents (D.deg + E.deg) P R (W P) (a ≫ₖ b) := by
    have hw : R.width = P.width - (D.deg + E.deg) := by rw [hb.width,ha.width,sub_add_eq_sub_sub]
    exact ⟨ha.good.seq h hb.good,hb.pos,hw,by
      rw [Cut.ker_seq,hb.ker,eq P (sub_pos.mp (hb.pos.trans_eq hw)) ha]⟩
  refine ⟨⟨_,add_nonneg D.nonneg E.nonneg,W,?_,fun e => full _ e,?_,?_⟩,
    rfl,fun ha hb => rep ha hb⟩
  · intro d
    rcases le_or_gt d (D.deg + E.deg) with hd|hd
    · constructor
      · rintro P rfl
        rw [full P hd]; exact Ivl.has_hi _
      · rintro P rfl g
        rw [full P hd,full (g • P) hd,← h.mobile.smul_obj]; rfl
      · intro P Q u e f hu
        rw [full P (e.trans_le hd), full Q (f.trans_le hd),hu.iso.image_hi]
    · have hd' := (le_add_of_nonneg_right E.nonneg).trans_lt hd
      constructor
      · rintro P rfl
        obtain ⟨Q,a,ha⟩ := D.exists_rep hd'
        rw [eq P hd ha]
        exact ha.good.hom.rel.rev.has_image _
      · rintro P rfl g
        obtain ⟨Q,a,ha⟩ := D.exists_rep hd'
        rw [eq P hd ha, eq (g • P) hd (ha.smul_rep h.mobile g),Cut.smul_image,
          Cut.smul_rev,E.smul]
      · rintro P Q u e rfl hu
        obtain ⟨R,a,ha⟩ := D.exists_rep hd'
        rw [eq Q hd ha, eq P (hd.trans_eq e.symm) (ha.pre h.mds hu),
          Cut.rev_seq,Cut.image_seq,
          hu.iso.image_rev_image (ha.good.hom.rel.rev.has_image _)]
  · intro P hp
    obtain ⟨Q,R,a,b,ha,hb⟩ := exists_pair hp
    exact ⟨_,_,rep ha hb⟩
  · intro P T c F hc hf
    obtain ⟨Q,R,a,b,ha,hb⟩ := exists_pair hc.lt
    have hr := rep ha hb
    rw [Chart.width_cut, sub_pos] at hf
    have hf' := hf.trans_eq (hc.width.trans hr.width.symm)
    have hf'' := hf'.trans_le (hb.good.width_le h.mds hb.pos)
    rw [(hc.good.res_ker_eq h hr.good hf hf').mpr (hc.ker.trans hr.ker.symm),
      h.mds.res_seq hb.good.horizontal]
    exact (rep (ha.res h.mds hf'') (hb.res h.mds hf')).ker

omit h [Uncountable ι] [A.ArrowLaws] [A.DetectionLaws] in
lemma IsSum.image {F : A.Divisor} (s : D.IsSum E F) (ha : D.Rep P Q a) (h : A.MDS) :
    a.image (F P) = E Q := by
  rw [s.apply ha,(ha.good.epic h).image_rev_image (E.has Q)]

lemma cancel (D E F : A.Divisor) : D + E ≤ D + F ↔ E ≤ F := by
  obtain ⟨P,hp⟩ := Chart.exists_width G ι (D.deg + F.deg + 1)
  obtain ⟨Q,a,ha⟩ := D.exists_rep (P := P) (by linarith [F.nonneg])
  have se := composes h D E
  have sf := composes h D F
  have hp' : (D + F).deg < P.width := by rw [sf.deg]; linarith
  have hq : F.deg < Q.width := by rw [ha.width]; linarith
  rw [le_iff h hp', le_iff h hq]
  constructor
  · intro e
    rw [← se.image ha h.mds, ← sf.image ha h.mds]
    exact Cut.image_mono_right e
  · intro e
    rw [se.apply ha,sf.apply ha]
    exact Cut.image_mono_right e

lemma assoc (D E F : A.Divisor) : (D + E) + F = D + (E + F) := by
  obtain ⟨P,hp⟩ := Chart.exists_width G ι (D.deg + E.deg + F.deg + 1)
  obtain ⟨Q,R,a,b,ha,hb⟩ := exists_pair (show D.deg + E.deg < P.width by linarith [F.nonneg])
  have hs := (composes h D E).seq ha hb
  refine ext_val h (P := P) (by rw [(composes h ..).deg,(composes h ..).deg]; linarith) ?_
  rw [(composes h ..).apply hs,(composes h ..).apply ha,(composes h ..).apply hb,
    Cut.rev_seq,Cut.image_seq]

end Slots.Divisor
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
