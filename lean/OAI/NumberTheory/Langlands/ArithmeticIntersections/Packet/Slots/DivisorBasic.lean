module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.ArrowAPI

/-!
# Basic divisor laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S} {P Q R T : Chart G ι} {a b : Cut S}
variable {F : MP G ι}

namespace Represents

variable {c : ℝ} {X : Cut S}

lemma lt (ha : A.Represents c P Q X a) : c < P.width :=
  sub_pos.mp (ha.width ▸ ha.pos)

lemma degree (ha : A.Represents c P Q X a) : c = P.width - Q.width := by
  rw [ha.width, sub_sub_cancel]

lemma nonneg (ha : A.Represents c P Q X a) (h : A.MDS) : 0 ≤ c := by
  rw [ha.degree]
  exact sub_nonneg.mpr (ha.good.width_le h ha.pos)

lemma size (ha : A.Represents c P Q X a) (h : A.MDS) :
    (A.obj P).size X = c := by
  have hp := ha.pos.trans_le (ha.good.width_le h ha.pos)
  have e := ha.good.hom.rank_nullity
  rw [(ha.good.epic h).ran, Ivl.size_hi, h.rk_obj,h.rk_obj,max_eq_left ha.pos.le,
    max_eq_left hp.le,ha.ker,ha.width] at e
  linarith

end Represents

variable {D E : A.Divisor}

namespace Divisor

lemma size (D : A.Divisor) (h : A.MDS) (P) :
    (A.obj P).size (D P) = min D.deg (max P.width 0) := by
  rcases le_or_gt P.width D.deg with hp|hp
  · rw [D.full hp,Ivl.size_hi,h.rk_obj,min_eq_right (max_le hp D.nonneg)]
  · obtain ⟨Q,a,ha⟩ := D.exists_rep hp
    rw [ha.size h, min_eq_left (hp.le.trans (le_max_left ..))]

lemma full_iff (D : A.Divisor) (h : A.MDS) {P} :
    D P = (A.obj P).hi ↔ P.width ≤ D.deg := by
  rw [← (D.has P).size_eq_rk, D.size h,h.rk_obj,min_eq_right_iff,max_le_iff]
  exact and_iff_left D.nonneg

lemma deg_le_of_le (h : A.MDS) (hp : E.deg < P.width) (hle : D P ≤ E P) :
    D.deg ≤ E.deg := by
  have g := (A.obj P).size_mono hle
  rw [D.size h,E.size h,max_eq_left (E.nonneg.trans hp.le),min_eq_left hp.le] at g
  exact (min_le_iff.mp g).resolve_right hp.not_ge

lemma image (D : A.Divisor) (h : A.MDS) (ha : A.HIso P Q a) : a.image (D P) = D Q := by
  have e := ha.iso.rk_eq
  rw [h.rk_obj,h.rk_obj] at e
  rcases le_or_gt P.width 0 with hp|hp
  · have hq : Q.width ≤ 0 := (le_max_left ..).trans_eq (e.symm.trans (max_eq_right hp))
    rw [D.full (hp.trans D.nonneg),D.full (hq.trans D.nonneg),ha.iso.image_hi]
  · have he : Q.width = P.width := by
      rw [max_eq_left hp.le] at e
      rcases max_choice Q.width 0 with h|h
      · exact (e.trans h).symm
      · exact (hp.ne' (e.trans h)).elim
    exact (D.invariant _).image rfl he ha

end Divisor

namespace Represents

lemma ker_res (ha : D.Rep P Q a) (h : A.MDS) (F) :
    (A.res Q F a).ker = D (P.cut F) := by
  rcases lt_or_ge 0 (Q.cut F).width with hw|hw
  · exact D.ker_res F ha hw
  · have hp : (P.cut F).width ≤ D.deg := by
      rw [Chart.width_cut]; rw [Chart.width_cut,ha.width] at hw
      linarith
    rw [Slots.res,Cut.ker_seq,A.ker_proj,(h.slot_full Q).mpr (by
      rwa [Chart.width_cut, sub_nonpos] at hw),ha.good.hom.rel.rev.image_hi, Cut.ran_rev,
      ha.good.hom.dom,D.full hp,hi_cut]

lemma res (ha : D.Rep P Q a) (h : A.MDS) (hf : F.mass < Q.width) :
    D.Rep (P.cut F) (Q.cut F) (A.res Q F a) where
  good := ha.good.res h F
  pos := by rw [Chart.width_cut]; exact sub_pos.mpr hf
  width := by rw [Chart.width_cut, Chart.width_cut, ha.width]; ring
  ker := ha.ker_res h F

lemma cut_formula (ha : D.Rep P Q a) (h : A.MDS) (F) :
    D (P.cut F) = a.rev.image (A.slot Q F) := by
  rw [← ha.ker_res h, Slots.res,Cut.ker_seq,A.ker_proj]

lemma arrowIso [A.DetectionLaws] (ha : D.Rep P Q a) (h : A.Scene)
    (hb : D.Rep R T b) (e : P.width = R.width) :
    A.ArrowIso P Q a R T b := by
  obtain ⟨u,hu⟩ := h.exists_iso e
  exact ha.good.arrowIso h.toSeams hb.good hu (by rw [ha.ker,hb.ker,D.image h.mds hu])

end Represents
namespace Divisor

section

variable [Infinite ι] [A.ArrowLaws] [A.DetectionLaws] (h : A.Scene)
include h

lemma cmp_le (hle : D.deg ≤ E.deg) (hq : E.deg < Q.width)
    (hp : Q.width ≤ P.width) : D P ≤ E P ↔ D Q ≤ E Q := by
  obtain ⟨F,hF⟩ := MP.exists_mass G ι (sub_nonneg.mpr hp)
  obtain ⟨R,a,ha⟩ := D.exists_rep (hle.trans_lt (hq.trans_le hp))
  obtain ⟨T,b,hb⟩ := E.exists_rep (hq.trans_le hp)
  have hr : F.mass < R.width := by rw [ha.width,hF]; linarith
  have ht : F.mass < T.width := by rw [hb.width,hF]; linarith
  have e : (P.cut F).width = Q.width := by rw [Chart.width_cut,hF,sub_sub_cancel]
  obtain ⟨u,hu⟩ := h.exists_iso e
  rw [← ha.ker, ← hb.ker, ← ha.good.res_ker_le h hb.good.horizontal hr ht,
    ha.ker_res h.mds,hb.ker_res h.mds]
  constructor
  · intro h'
    rw [← D.image h.mds hu, ← E.image h.mds hu]
    exact Cut.image_mono_right h'
  · intro h'
    rw [← D.image h.mds hu.rev, ← E.image h.mds hu.rev]
    exact Cut.image_mono_right h'

lemma le_iff (hp : E.deg < P.width) : D ≤ E ↔ D P ≤ E P := by
  refine ⟨fun he => he.2 P, fun hP => ?_⟩
  have hle := deg_le_of_le h.mds hp hP
  refine ⟨hle, fun Q => ?_⟩
  rcases le_or_gt Q.width E.deg with hQ|hQ
  · rw [E.full hQ]
    exact (D.has Q).2
  rcases le_total Q.width P.width with e|e
  · exact (cmp_le h hle hQ e).mp hP
  · exact (cmp_le h hle hp e).mpr hP

lemma ext_val (hp : D.deg < P.width) (he : D P = E P) : D = E := by
  have hle := (le_iff h hp).mpr he.ge
  exact le_antisymm ((le_iff h (hle.1.trans_lt hp)).mpr he.le) hle

end

/-- Slot epic epoch for this divisor: every representative maps slots there onto. -/
def Onto (D : A.Divisor) (i : ι) : Prop :=
  ∀ ⦃P Q a⦄, D.Rep P Q a → A.OntoAt P Q a i

section

variable [Infinite ι] [A.DetectionLaws] (h : A.Scene)
include h

lemma ontoAt_iff (ha : D.Rep P Q a) (hb : D.Rep R T b) (i)
    (hle : R.width ≤ P.width) :
    A.OntoAt P Q a i ↔ A.OntoAt R T b i := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨f,hf⟩ := exists_profile_mass G (sub_nonneg.mpr hle)
  let F := Finsupp.single j f
  have e : F.mass = P.width - R.width := (MP.mass_single ..).trans hf
  have hq : F.mass < Q.width := by rw [ha.width,e]; linarith [hb.lt]
  have hi : i ∉ F.support := Finsupp.notMem_support_iff.mpr (Finsupp.single_eq_of_ne' hj)
  rw [← h.mds.ontoAt_res_iff ha.good.horizontal hq hi]
  have ep : (P.cut F).width = R.width := by rw [Chart.width_cut,e,sub_sub_cancel]
  have ha' := ha.res h.mds hq
  exact ⟨(ha'.arrowIso h hb ep).ontoAt i, (hb.arrowIso h ha' ep.symm).ontoAt i⟩

lemma onto_iff (ha : D.Rep P Q a) (i) : D.Onto i ↔ A.OntoAt P Q a i := by
  refine ⟨fun h => h ha,fun ho R T b hb => ?_⟩
  rcases le_total R.width P.width with e|e
  · exact (ontoAt_iff h ha hb i e).mp ho
  · exact (ontoAt_iff h hb ha i e).mpr ho

lemma countable [A.ArrowLaws] (D : A.Divisor) : {i | ¬ D.Onto i}.Countable := by
  obtain ⟨P,hP⟩ := Chart.exists_width G ι (D.deg + 1)
  obtain ⟨Q,a,ha⟩ := D.exists_rep (P := P) (by rw [hP]; linarith)
  simpa only [onto_iff h ha] using ha.good.countable h

end

lemma le_cut (D : A.Divisor) (h : A.MDS) (P F) :
    D P ⊔ A.slot P F ≤ D (P.cut F) := by
  apply sup_le _ (D.has (P.cut F)).1
  rcases le_or_gt (P.cut F).width D.deg with hp|hp
  · rw [D.full hp]; exact (D.has P).2
  rw [Chart.width_cut] at hp
  obtain ⟨Q,a,ha⟩ := D.exists_rep (hp.trans_le (sub_le_self _ (MP.mass_nonneg _)))
  rw [← ha.ker_res h F,← ha.ker]
  exact Cut.ker_le_seq ..

lemma cut_of_onto (h : A.MDS) {i} (hi : D.Onto i) (P f) :
    D (P.cut (Finsupp.single i f)) = D P ⊔ A.slot P (Finsupp.single i f) := by
  rcases le_or_gt P.width D.deg with hp|hp
  · exact le_antisymm (((D.has (P.cut _)).2.trans (D.full hp).ge).trans le_sup_left) (D.le_cut h ..)
  obtain ⟨Q,a,ha⟩ := D.exists_rep hp
  rw [ha.cut_formula h,← hi ha f,ha.good.hom.rev_image_image (h.has_slot ..),ha.ker,sup_comm]

lemma exists_cut [Uncountable ι] [A.DetectionLaws] [A.ArrowLaws]
    (D : A.Divisor) (h : A.Scene) {d : ℝ} (hd : 0 ≤ d) :
    ∃ F : MP G ι, F.mass = d ∧ ∀ P, D (P.cut F) = D P ⊔ A.slot P F := by
  have hi : {i | D.Onto i}.Infinite := infinite_of_countable_compl (D.countable h)
  obtain ⟨i,hi⟩ := hi.nonempty
  obtain ⟨f,hf⟩ := exists_profile_mass G hd
  exact ⟨Finsupp.single i f, (MP.mass_single ..).trans hf,
    fun P => cut_of_onto h.mds hi P f⟩

end Divisor
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
