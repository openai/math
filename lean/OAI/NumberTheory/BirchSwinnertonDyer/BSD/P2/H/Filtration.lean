module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Upper and lower portions of the slope filtration

A slope upper bound passes to subobjects; a lower bound passes to
quotients (even under a generically epi map). We characterize slope
prefix subobjects by a lower bound on them and a complementary upper
bound on the quotients. Also vanishing of maps, extension stability,
and formulas for the transforms of both portions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

variable {A : Arith} {X Y : A.C} {S : Subobject X} {b s t : ℝ}

lemma SlopesLE.of_mono (h : SlopesLE Y s) (f : X ⟶ Y) [Mono f] : SlopesLE X s :=
  le_antisymm ((H0_le_of_mono f _).trans_eq h) (H0_nonneg ..)

lemma SlopesGE.of_genEpi (h : SlopesGE X s) (f : X ⟶ Y) [Epi (A.η.map f)] : SlopesGE Y s :=
  le_antisymm ((H1_le_of_genEpi f _).trans_eq h) (H1_nonneg ..)

lemma SlopesGE.of_epi (h : SlopesGE X s) (f : X ⟶ Y) [Epi f] : SlopesGE Y s :=
  h.of_genEpi f

lemma SlopesLT.eq (h : SlopesLT X s) : geSub X s = ⊥ := h
lemma SlopesGT.eq (h : SlopesGT X s) : gtSub X s = ⊤ := h

lemma geSub_eq_top_iff : geSub X s = ⊤ ↔ geCut X s = ⊤ := by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · rw [← liftCut_geSub, h, liftCut_top]
  · rw [geSub, h, sat_top]

lemma gtSub_eq_top_iff : gtSub X s = ⊤ ↔ gtCut X s = ⊤ := by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · rw [← liftCut_gtSub, h, liftCut_top]
  · rw [gtSub, h, sat_top]

lemma geSub_eq_bot_iff [Bundle X] : geSub X s = ⊥ ↔ geCut X s = ⊥ := by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · rw [← liftCut_geSub, h, liftCut_bot]
  · rw [geSub, h, sat_bot]

lemma gtSub_eq_bot_iff [Bundle X] : gtSub X s = ⊥ ↔ gtCut X s = ⊥ := by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · rw [← liftCut_gtSub, h, liftCut_bot]
  · rw [gtSub, h, sat_bot]

lemma SlopesLT.of_mono (h : SlopesLT Y s) (f : X ⟶ Y) [Mono f] : SlopesLT X s := by
  apply Subobject.push_injective f
  rw [Subobject.push_bot]
  exact le_bot_iff.mp ((push_geSub_le f s).trans_eq h)

lemma SlopesGT.of_genEpi (h : SlopesGT X s) (f : X ⟶ Y) [Epi (A.η.map f)] : SlopesGT Y s := by
  apply gtSub_eq_top_iff.mpr
  apply top_le_iff.mp
  refine le_trans ?_ (push_gtCut_le f s)
  rw [gtSub_eq_top_iff.mp h, pushCut, Subobject.push_top,
      Subobject.image_eq_top_iff.mpr inferInstance]

lemma SlopesGT.of_epi (h : SlopesGT X s) (f : X ⟶ Y) [Epi f] : SlopesGT Y s :=
  h.of_genEpi f

lemma SlopesLE.sub (h : SlopesLE X s) (S : Subobject X) : SlopesLE (S : A.C) s :=
  h.of_mono S.arrow

lemma SlopesLT.sub (h : SlopesLT X s) (S : Subobject X) : SlopesLT (S : A.C) s :=
  h.of_mono S.arrow

lemma SlopesGE.quot (h : SlopesGE X s) (S : Subobject X) : SlopesGE S.quot s :=
  h.of_epi S.proj

lemma SlopesGT.quot (h : SlopesGT X s) (S : Subobject X) : SlopesGT S.quot s :=
  h.of_epi S.proj

lemma SlopesGE.image_le (h : SlopesGE X s) (f : X ⟶ Y) :
    imageSubobject f ≤ geSub Y s := by
  rw [← Subobject.push_top, ← slopesGE_iff.mp h]
  exact push_geSub_le f s

lemma SlopesGT.image_le (h : SlopesGT X s) (f : X ⟶ Y) :
    imageSubobject f ≤ gtSub Y s := by
  rw [← Subobject.push_top, ← h.eq]
  exact push_gtSub_le f s

lemma SlopesLE.le_kernel (h : SlopesLE Y s) (f : X ⟶ Y) :
    gtSub X s ≤ kernelSubobject f :=
  Subobject.push_eq_bot_iff.mp <| le_bot_iff.mp
    ((push_gtSub_le f s).trans_eq (slopesLE_iff.mp h))

lemma SlopesLT.le_kernel (h : SlopesLT Y s) (f : X ⟶ Y) :
    geSub X s ≤ kernelSubobject f :=
  Subobject.push_eq_bot_iff.mp <| le_bot_iff.mp ((push_geSub_le f s).trans_eq h)

lemma SlopesGE.hom_eq_zero (hx : SlopesGE X s) (hy : SlopesLT Y s) (f : X ⟶ Y) :
    f = 0 :=
  Subobject.image_eq_bot_iff.mp <| le_bot_iff.mp ((hx.image_le f).trans_eq hy)

lemma SlopesGT.hom_eq_zero (hx : SlopesGT X s) (hy : SlopesLE Y s) (f : X ⟶ Y) :
    f = 0 :=
  Subobject.image_eq_bot_iff.mp <| le_bot_iff.mp
    ((hx.image_le f).trans_eq (slopesLE_iff.mp hy))

lemma SlopesGE.le_geSub (h : SlopesGE (S : A.C) s) : S ≤ geSub X s := by
  simpa only [← Subobject.push_top, Subobject.push_arrow_top] using h.image_le S.arrow

lemma SlopesGT.le_gtSub (h : SlopesGT (S : A.C) s) : S ≤ gtSub X s := by
  simpa only [← Subobject.push_top, Subobject.push_arrow_top] using h.image_le S.arrow

lemma SlopesLE.gtSub_le (h : SlopesLE S.quot s) : gtSub X s ≤ S := by
  simpa only [← Subobject.pull_bot, Subobject.pull_proj_bot] using h.le_kernel S.proj

lemma SlopesLT.geSub_le (h : SlopesLT S.quot s) : geSub X s ≤ S := by
  simpa only [← Subobject.pull_bot, Subobject.pull_proj_bot] using h.le_kernel S.proj

lemma Winning.ge (h : Winning S s) : SlopesGE (S : A.C) s := by
  rw [SlopesGE, H1, sub_eq_zero]
  exact le_antisymm ((H0_sub_le S _).trans_eq h.value.symm) (chi_le_H0 ..)

lemma Winning.le (h : Winning S s) : SlopesLE S.quot s := by
  apply slopesLE_of_subchi_nonpos
  intro T
  have ht := subchi_le_H0 (T.pull S.proj) (-s)
  rw [subchi_pull_proj, h.value] at ht
  linarith only [ht]

lemma winning_iff : Winning S s ↔ SlopesGE (S : A.C) s ∧ SlopesLE S.quot s := by
  refine ⟨fun h ↦ ⟨h.ge,h.le⟩, fun ⟨hg,hl⟩ ↦ winning_of_ge ?_⟩
  have h := H0_sub_quot S (-s)
  rwa [hg.H0_eq_chi, hl.H0_zero, add_zero] at h

lemma slopesGE_geSub (X : A.C) (s : ℝ) : SlopesGE (geSub X s : A.C) s :=
  (winning_geSub X s).ge

lemma slopesLE_quot_gtSub (X : A.C) (s : ℝ) : SlopesLE (gtSub X s).quot s :=
  (winning_gtSub X s).le

lemma slopesGT_gtSub (X : A.C) (s : ℝ) : SlopesGT (gtSub X s : A.C) s := by
  apply slopesGT_of_subchi_lt
  intro T hne
  refine lt_of_not_ge fun hT ↦ hne (top_le_iff.mp ?_)
  have h : Winning (T.push (gtSub X s).arrow) s := by
    apply winning_of_ge
    rw [subchi_push_of_mono, ← subchi_gtSub]
    exact hT
  rw [← Subobject.push_le_push_iff (gtSub X s).arrow, Subobject.push_arrow_top]
  exact h.gtSub_le

lemma slopesLT_quot_geSub (X : A.C) (s : ℝ) : SlopesLT (geSub X s).quot s := by
  apply slopesLT_of_subchi_neg
  intro T hne
  refine lt_of_not_ge fun hT ↦ hne (le_bot_iff.mp ?_)
  have h : Winning (T.pull (geSub X s).proj) s := by
    apply winning_of_ge
    rw [subchi_pull_proj, subchi_geSub]
    exact le_add_of_nonneg_right hT
  rw [← Subobject.pull_le_pull_iff (geSub X s).proj, Subobject.pull_proj_bot]
  exact h.le_geSub

lemma eq_geSub_iff : S = geSub X s ↔ SlopesGE (S : A.C) s ∧ SlopesLT S.quot s := by
  refine ⟨?_, fun ⟨hg,hl⟩ ↦ hg.le_geSub.antisymm hl.geSub_le⟩
  rintro rfl
  exact ⟨slopesGE_geSub .., slopesLT_quot_geSub ..⟩

lemma eq_gtSub_iff : S = gtSub X s ↔ SlopesGT (S : A.C) s ∧ SlopesLE S.quot s := by
  refine ⟨?_, fun ⟨hg,hl⟩ ↦ hg.le_gtSub.antisymm hl.gtSub_le⟩
  rintro rfl
  exact ⟨slopesGT_gtSub .., slopesLE_quot_gtSub ..⟩

section Extensions

variable {Z : A.C} {f : X ⟶ Y} {g : Y ⟶ Z} [Mono f]

lemma slopesLE_pair (h : imageSubobject f = kernelSubobject g)
    (hx : SlopesLE X s) (hz : SlopesLE Z s) : SlopesLE Y s := by
  refine le_antisymm ?_ (H0_nonneg ..)
  simpa only [hx.H0_zero, hz.H0_zero, add_zero] using H0_pair h (-s)

lemma slopesGE_pair [Epi g] (h : imageSubobject f = kernelSubobject g)
    (hx : SlopesGE X s) (hz : SlopesGE Z s) : SlopesGE Y s := by
  refine le_antisymm ?_ (H1_nonneg ..)
  simpa only [hx.H1_zero, hz.H1_zero, add_zero] using H1_pair h (-s)

lemma slopesLT_pair (h : imageSubobject f = kernelSubobject g)
    (hx : SlopesLT X s) (hz : SlopesLT Z s) : SlopesLT Y s := by
  apply slopesLT_of_subchi_neg
  intro T hT
  rw [subchi_pair h]
  by_cases he : T.push g = ⊥
  · rw [he, subchi_bot, add_zero]
    apply hx.subchi_neg
    intro he'
    have hl := Subobject.push_eq_bot_iff.mp he
    rw [← h] at hl
    apply hT
    rw [← Subobject.push_pull_of_le hl, he', Subobject.push_bot]
  · exact add_neg_of_nonpos_of_neg (hx.le.subchi_nonpos _) (hz.subchi_neg he)

lemma slopesGT_pair [Epi g] (h : imageSubobject f = kernelSubobject g)
    (hx : SlopesGT X s) (hz : SlopesGT Z s) : SlopesGT Y s := by
  apply slopesGT_of_subchi_lt
  intro T hT
  rw [subchi_pair h, chi_pair h]
  by_cases he : T.pull f = ⊤
  · refine add_lt_add_of_le_of_lt (hx.ge.subchi_le _) (hz.subchi_lt ?_)
    intro he'
    have hl := Subobject.pull_eq_top_iff.mp he
    rw [h] at hl
    apply hT
    rw [← Subobject.pull_push_of_le hl, he', Subobject.pull_top]
  · exact add_lt_add_of_lt_of_le (hx.subchi_lt he) (hz.ge.subchi_le _)

lemma semistable_pair [Epi g] (h : imageSubobject f = kernelSubobject g)
    (hx : Semistable X s) (hz : Semistable Z s) : Semistable Y s :=
  ⟨slopesLE_pair h hx.le hz.le,slopesGE_pair h hx.ge hz.ge⟩

end Extensions

lemma Winning.H0_add (h : Winning S s) (b : ℝ) :
    H0 X b = H0 (S : A.C) b + H0 S.quot b := by
  refine (H0_sub_quot S b).antisymm ?_
  rcases le_total s (-b) with hs | hs
  · have := (h.le.mono hs).H0_zero
    rw [neg_neg] at this
    rw [this, add_zero]
    exact H0_sub_le ..
  · have := (h.ge.mono hs).H0_eq_chi
    rw [neg_neg] at this
    rw [this]
    exact le_H0_pair (image_arrow_eq_kernel_proj S) _

lemma Winning.H1_add (h : Winning S s) (b : ℝ) :
    H1 X b = H1 (S : A.C) b + H1 S.quot b := by
  unfold H1
  rw [h.H0_add, chi_sub_quot S, subchi]
  ring

open Filter SharedCat
open scoped Topology

lemma SlopesGT.tendsto_H1_div (h : SlopesGT X s) :
    Tendsto (fun u ↦ H1 X (-s-u) / u) (𝓝[>] 0) (𝓝 0) := by
  have lim := deriv_left_H1 X (-s)
  rw [neg_neg, gtSub_eq_top_iff.mp h, size_cut_top, sub_self] at lim
  simpa only [h.ge.H1_zero, zero_sub, neg_div, neg_neg, neg_zero] using lim.neg

lemma SlopesLT.tendsto_H0_div (h : SlopesLT X s) :
    Tendsto (fun u ↦ H0 X (-s+u) / u) (𝓝[>] 0) (𝓝 0) := by
  let := h.le.bundle
  simpa only [h.le.H0_zero, sub_zero, neg_neg, geSub_eq_bot_iff.mp h, size_bot]
    using deriv_right_H0 X (-s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
