module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.MovingCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.RefineEstimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Slot quotient price

For regular profiles, the quotient rate is exactly the moment.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace Box

open Profile
open scoped NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ} {B : Box L} {f : Profile G}

lemma moment_lower (h : f ≤ B.profile) : B.band.lower * f.mass ≤ f.moment := by
  let c : ℝ≥0 := ⟨_,B.band.lower_pos.le⟩
  change (c : ℝ) * _ ≤ _
  rw [← mass_smul,moment_eq_mass_weight]
  refine mass_le_mass fun z => ?_
  rw [Profile.smul_apply,weight_apply,one_mul]
  rcases (f.nonneg_apply z).eq_or_lt with e|pos
  · rw [← e,mul_zero,mul_zero]
  have m := (bar_pos_iff ..).mp (pos.trans_le (h z))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr m.1.1.le) pos.le

lemma moment_sub_lower (h : f ≤ B.profile) :
    B.band.lower * (B.mass - f.mass) ≤ B.moment - f.moment := by
  have l := moment_lower (show B.profile - f ≤ B.profile from tsub_le_self)
  rwa [mass_sub_of_le h,moment_sub_of_le h,mass_profile,moment_profile] at l

end Box

namespace Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}

include hl ht
variable [LengthComplete R.G]

lemma Valid.qdeg_zero (B w) : l.qdeg B w 0 = 0 := by
  rw [qdeg,(hl.slot_laws ht B w).zero,Bundle.d_top,EReal.toReal_coe,sub_self,zero_div]

lemma Valid.qrate_zero (B) : l.qrate B 0 = 0 := by
  rw [qrate,hl.qdeg_zero ht,hl.qdeg_zero ht,sub_self]

lemma Valid.qdeg_clip (B w f) : l.qdeg B w (f ⊓ B.profile) = l.qdeg B w f := by
  rw [qdeg,qdeg,(hl.slot_laws ht B w).clip]

namespace Regular

variable (r : l.Regular f)
include r

lemma qdeg_submod (s : l.Regular g) (B w) :
    l.qdeg B w (f ⊔ g) + l.qdeg B w (f ⊓ g) ≤ l.qdeg B w f + l.qdeg B w g := by
  have h := (t.S B w).d_add_d_le (l.slotK B w f) (l.slotK B w g)
  have i := (r.inf hl ht s B w).d_eq
  have j := (r.sup hl ht s B w).d_eq
  rw [← (hl.slot_laws ht B w).inf, ← (hl.slot_laws ht B w).sup,
    i,j,(r B w).d_eq,(s B w).d_eq, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  unfold qdeg
  rw [← add_div, ← add_div,i,j,(r B w).d_eq,(s B w).d_eq]
  simp only [EReal.toReal_coe]
  exact div_le_div_of_nonneg_right (by linarith only [h]) ht.mult_pos.le

private lemma qrate_mod (s : l.Regular g) (B) :
    l.qrate B (f ⊔ g) + l.qrate B (f ⊓ g) = l.qrate B f + l.qrate B g :=
  (((r.sup hl ht s).runs_qrate hl ht B).add ((r.inf hl ht s).runs_qrate hl ht B)).rate_eq
    ((r.runs_qrate hl ht B).add (s.runs_qrate hl ht B)) (r.qdeg_submod hl ht s B)

lemma qdeg_le_of_box (le : C ≤ B) (w) :
    l.qdeg B w (f ⊓ C.profile) ≤ l.qdeg C w f :=
  div_le_div_of_nonneg_right
    ((r.clip hl ht C B w).deg_quot_le (r C w) (f := t.res B C w) (ht.resG_epic le w)
      (hl.slot_res_pull ht w le f)) ht.mult_pos.le

private lemma qrate_eq_of_box (le : C ≤ B) (fit : f ≤ C.profile) :
    l.qrate B f = l.qrate C f := by
  refine (r.runs_qrate hl ht B).rate_eq (r.runs_qrate hl ht C) (fun w => ?_)
  simpa only [inf_eq_left.mpr fit] using r.qdeg_le_of_box hl ht le w

private lemma error (fit : f ≤ B.profile) :
    |l.qrate B f - f.moment| ≤ B.age * (B.band.len * B.band.moment) := by
  have lo := r.qrate_lower hl ht B
  have hi := r.qrate_sub_lower hl ht B
  rw [inf_eq_left.mpr fit] at lo hi
  have bound : |l.qrate B f - f.moment| ≤ B.moment - B.band.lower * B.mass := by
    rw [abs_le]
    constructor <;> linarith only [lo,hi,Box.moment_lower fit,Box.moment_sub_lower fit]
  apply bound.trans
  unfold Box.moment Box.mass
  linarith only [mul_le_mul_of_nonneg_left B.band.moment_sub_le B.pos.le]

lemma qrate_eq_fit (fit : f ≤ B.profile) : l.qrate B f = f.moment := by
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine B.band.nonpos_of_refine B.age (fun s ps => ?_)
  rw [← ps.sup_clip_box fit]
  refine (disjoint_sup_sum_induction (p := fun g a => l.Regular g ∧ |l.qrate B g - g.moment| ≤ a)
    (ps.pairwise_clip B.pos f) ?_ ?_ ?_).2
  · refine ⟨hl.regular_zero ht,?_⟩
    change |l.qrate B 0 - (0 : Profile G).moment| ≤ 0
    rw [hl.qrate_zero ht,moment_zero,sub_zero,abs_zero]
  · rintro g h a b d ⟨rg,ig⟩ ⟨rh,ih⟩
    refine ⟨rg.sup hl ht rh,?_⟩
    have e : g ⊓ h = 0 := d.eq_bot
    have m := moment_sup_add_moment_inf g h
    have q := rg.qrate_mod hl ht rh B
    rw [e,moment_zero,add_zero] at m
    rw [e,hl.qrate_zero ht,add_zero] at q
    rw [m,q,add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add ig ih)
  · intro I hi
    have ri := r.clip hl ht (B.withBand I)
    refine ⟨ri,?_⟩
    change |l.qrate B (f ⊓ (B.withBand I).profile) - _| ≤ _
    rw [ri.qrate_eq_of_box hl ht (ps.box_le hi) inf_le_right]
    exact ri.error hl ht inf_le_right

lemma runs_qdeg (B) :
    RunsAt (fun w => l.qdeg B w f) (f ⊓ B.profile).moment := by
  have h := (r.clip hl ht B).qrate_eq_fit hl ht inf_le_right
  rw [qrate,hl.qdeg_clip ht,hl.qdeg_clip ht] at h
  exact h ▸ r.runs_qrate hl ht B

end Regular
end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
