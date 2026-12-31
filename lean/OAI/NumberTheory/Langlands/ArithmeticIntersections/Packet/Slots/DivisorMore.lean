module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorBasic

/-!
# Further laws of divisor representatives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}
variable {D E : A.Divisor}

namespace Divisor

lemma size_eq_deg (D : A.Divisor) (h : A.MDS) (hp : D.deg ≤ P.width) :
    (A.obj P).size (D P) = D.deg :=
  (D.size h P).trans (min_eq_left (hp.trans (le_max_left ..)))

lemma least (h : A.MDS) (hd : D.deg = 0) (E) : D ≤ E := by
  refine ⟨hd.trans_le E.nonneg,fun P => ?_⟩
  have g : D P = (A.obj P).lo :=
    (D.has P).size_eq_zero.mp (by rw [D.size h,hd,min_eq_left (le_max_right ..)])
  exact g.trans_le (E.has P).1

lemma strictMono_deg (h : A.MDS) : StrictMono (fun D : A.Divisor => D.deg) := by
  intro D E hlt
  refine (deg_mono hlt.le).lt_of_ne fun e => hlt.ne (Divisor.ext e (funext fun P => ?_))
  change D.deg = E.deg at e
  exact Ivl.eq_of_le_of_size_ge (I := A.obj P) (hlt.le.2 P) (by rw [E.size h,D.size h,e])

lemma image_proj (D : A.Divisor) (h : A.MDS) (P F) :
    (A.proj P F).image (D P) ≤ D (P.cut F) := by
  rw [h.image_proj F (D.has P)]
  exact D.le_cut h ..

/-- Flat cut for a divisor. -/
def Clean (D : A.Divisor) (F : MP G ι) : Prop :=
  ∀ P, D (P.cut F) = D P ⊔ A.slot P F

namespace Clean

variable (h : A.MDS) {F : MP G ι} (hd : D.Clean F)
include h hd

lemma image (P) : (A.proj P F).image (D P) = D (P.cut F) :=
  (h.image_proj F (D.has P)).trans (hd P).symm

lemma inf (hp : D.deg ≤ (P.cut F).width) :
    D P ⊓ A.slot P F = (A.obj P).lo := by
  have hp' : D.deg ≤ P.width := hp.trans <| by
    rw [Chart.width_cut]; exact sub_le_self _ (MP.mass_nonneg _)
  have e := (h.epic_proj P F).hom.size_image (D.has P)
  rw [hd.image h, A.ker_proj,D.size_eq_deg h hp, D.size_eq_deg h hp'] at e
  exact ((D.has P).inf (h.has_slot P F)).size_eq_zero.mp (by linarith)

end Clean

lemma Onto.clean {i} (hi : D.Onto i) (h : A.MDS) (f) :
    D.Clean (Finsupp.single i f) := fun P => cut_of_onto h hi P f

variable [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
include h

lemma exists_good (D : A.Divisor) (hp : Q.width ≤ P.width) :
    ∃ a, A.Good P Q a ∧ a.image (D P) = D Q := by
  obtain ⟨F,hf,hc⟩ := D.exists_cut h (sub_nonneg.mpr hp)
  have he : (P.cut F).width = Q.width := by rw [Chart.width_cut,hf,sub_sub_cancel]
  obtain ⟨u,hu⟩ := h.exists_iso he
  exact ⟨_,(h.mds.good_proj P F).seq_hiso hu,
    by rw [Cut.image_seq,Clean.image h.mds hc,D.image h.mds hu]⟩

end Divisor

lemma HIso.width (hu : A.HIso P Q a) (h : A.MDS) (hp : 0 < P.width) :
    Q.width = P.width := by
  have e := hu.iso.rk_eq
  rw [h.rk_obj,h.rk_obj,max_eq_left hp.le] at e
  rcases max_choice Q.width 0 with k|k
  · exact (e.trans k).symm
  · exact (hp.ne' (e.trans k)).elim

namespace Represents

lemma post (ha : D.Rep P Q a) (h : A.MDS) (hu : A.HIso Q R b) :
    D.Rep P R (a ≫ₖ b) where
  good := ha.good.seq_hiso hu
  pos := ha.pos.trans_eq (hu.width h ha.pos).symm
  width := (hu.width h ha.pos).trans ha.width
  ker := by
    rw [Cut.ker_seq,hu.iso.ker,ha.good.hom.rel.rev.image_lo,Cut.mulVal_rev,ha.ker]

lemma pre (ha : D.Rep P Q a) (h : A.MDS) (hu : A.HIso R P b) :
    D.Rep R Q (b ≫ₖ a) where
  good := hu.seq_good ha.good
  pos := ha.pos
  width := by rw [hu.rev.width h (D.nonneg.trans_lt ha.lt), ha.width]
  ker := by rw [Cut.ker_seq,ha.ker,D.image h hu.rev]

lemma factor [A.DetectionLaws] (ha : D.Rep P Q a) (hb : D.Rep P R b)
    (h : A.Scene) : ∃ u, A.HIso Q R u ∧ a ≫ₖ u = b :=
  let e := ha.ker.trans hb.ker.symm
  ⟨_,ha.good.hiso_factor h.toSeams hb.good e,
    (ha.good.epic h.mds).seq_factor hb.good.hom.rel e.le⟩

lemma unres [Infinite ι] [A.DetectionLaws] [A.ArrowLaws] (h : A.Scene)
    (ha : A.Horizontal P Q a) {F}
    (hd : D.Rep (P.cut F) (Q.cut F) (A.res Q F a)) : D.Rep P Q a := by
  have hf := hd.pos
  rw [Chart.width_cut,sub_pos] at hf
  have he : Q.width = P.width - D.deg := by
    have g := hd.width
    rw [Chart.width_cut,Chart.width_cut] at g
    linarith
  have hq := (MP.mass_nonneg _).trans_lt hf
  have hg := (h.mds.good_res_iff ha hf).mp hd.good
  obtain ⟨T,b,hb⟩ := D.exists_rep (P := P) (by linarith)
  refine ⟨hg,hq,he,?_⟩
  rw [← hb.ker,← hg.res_ker_eq h hb.good hf (by rw [hb.width,← he]; exact hf),
    hd.ker,hb.ker_res h.mds]

end Represents

namespace Divisor

lemma exists_rep_to [A.DetectionLaws] (D : A.Divisor) (h : A.Scene)
    (he : Q.width = P.width - D.deg) (hq : 0 < Q.width) :
    ∃ a, D.Rep P Q a := by
  obtain ⟨T,a,ha⟩ := D.exists_rep (sub_pos.mp (hq.trans_eq he))
  obtain ⟨u,hu⟩ := h.exists_iso (ha.width.trans he.symm)
  exact ⟨_,ha.post h.mds hu⟩

end Divisor
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
