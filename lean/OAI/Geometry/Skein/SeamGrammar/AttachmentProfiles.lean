import OAI.Geometry.Skein.EnhancedSewing.Excision
import OAI.Geometry.Skein.SeamGrammar.CollarProfiles

/-!
Explicit collar profiles leave room for a side attachment at the specified heights.
-/

namespace OAI.Geometry.Skein.SeamGrammar.AttachmentProfiles

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting EnhancedSewing
open Set Function Filter _root_.Topology

private lemma exists_collarProfile_fixedAbove :
    ∃ s : CollarProfile,
      s (-1) = 1/3 ∧ s.FixesEnd true 1 ∧ ∀ x, 1 ≤ x → s x = x := by
  let start := Manifold.Collars.IncreasingDiffeo.translate (4/3)
  have h : start (-1) = 1/3 := by change (-1:ℝ)+_=_; norm_num
  obtain ⟨q, _, u, hl, hu, a, b⟩ := start.splice .refl (show (-1 : ℝ) < 1 by norm_num) (by
    rw [h]
    change (1 : ℝ)/3 < 1
    norm_num)
  have e := (a (-1) hl.le).trans h
  let s : CollarProfile := ⟨q, by rw [e]; norm_num, (b 1 hu.le).le⟩
  refine ⟨s, e, ?_, fun _ hx => b _ (hu.le.trans hx)⟩
  rw [CollarProfile.fixesEnd_one_iff, endpoint]
  exact (eventually_ge_nhds hu).mono fun _ hx => b _ hx

def upperProfile : CollarProfile := exists_collarProfile_fixedAbove.choose

lemma upperProfile_low : upperProfile (-1) = 1/3 := exists_collarProfile_fixedAbove.choose_spec.1

lemma upperProfile_high (x) (hx : 1 ≤ x) : upperProfile x = x := exists_collarProfile_fixedAbove.choose_spec.2.2 _ hx

def lowerProfile : CollarProfile :=
  ⟨.affine (2/3) (-(1/3)) (by norm_num),
   by norm_num [Manifold.Collars.IncreasingDiffeo.affine], by norm_num [Manifold.Collars.IncreasingDiffeo.affine]⟩

lemma lowerProfile_apply (x) : lowerProfile x = 2/3*x + -(1/3) := rfl

lemma lowerProfile_high : lowerProfile 1 = 1/3 := by rw [lowerProfile_apply]; norm_num

def east : SideAttachment true :=
  ⟨upperProfile, lowerProfile, exists_collarProfile_fixedAbove.choose_spec.2.1,
      lowerProfile_high.le.trans upperProfile_low.ge⟩

def sideAttachment : (b : Bool) → SideAttachment b
  | true => east
  | false => east.reversal

def contact : Bool → Band
  | true => ⟨1/3,by norm_num⟩
  | false => ⟨-(1/3),by norm_num⟩

lemma boundary (b) : deep b (contact b) = halfDepth := by
  apply Subtype.ext
  cases b <;> norm_num [contact, deep_false, deep_true, contractProfile_apply, halfProfile_apply, endpoint, halfDepth]

lemma east_contact :
    (sideAttachment true).intervalProfile 1 ≤ (contact true).val ∧
    (contact true).val ≤ (sideAttachment true).profile (-1) :=
  ⟨lowerProfile_high.le, upperProfile_low.ge⟩

lemma west_contact :
    (sideAttachment false).profile 1 ≤ (contact false).val ∧
    (contact false).val ≤ (sideAttachment false).intervalProfile (-1) := by
  refine ⟨neg_le_neg upperProfile_low.ge, ?_⟩
  change _ ≤ lowerProfile.reversal (-1)
  rw [CollarProfile.reversal_neg, lowerProfile_high]
  exact le_rfl

lemma intervalColor_deep (b x) :
    deep b ((sideAttachment b).intervalProfile.bandMap x) = collarTime b x := by
  apply Subtype.ext
  cases b
  · rw [deep_false, contractProfile_apply, halfProfile_apply, endpoint]
    change -(3/4*((lowerProfile.reversal x.val + -1)/2)) = (1-x.val)/4
    rw [CollarProfile.reversal_apply, lowerProfile_apply]
    ring
  · rw [deep_true, contractProfile_apply, halfProfile_apply, endpoint]
    change 3/4*((lowerProfile x.val + 1)/2) = (1+x.val)/4
    rw [lowerProfile_apply]
    ring

def convert : Manifold.Collars.IncreasingDiffeo := (contractProfile * halfProfile true).toIncreasingDiffeo

lemma convert_apply (x) : convert x = 3/4*((x+1)/2) := rfl

def compression : Manifold.Collars.IncreasingDiffeo :=
  convert.symm.trans (upperProfile.trans convert)

lemma compression_apply (x) :
    compression (convert x) = convert (upperProfile x) := by
  change convert (upperProfile (convert.symm (convert x))) = _
  rw [convert.left]

lemma compression_low : compression 0 = 1/2 := by
  rw [show (0:ℝ) = convert (-1) by norm_num [convert_apply],
      compression_apply, upperProfile_low, convert_apply]
  norm_num

lemma compression_high (x) (hx : 3/4 ≤ x) : compression x = x := by
  obtain ⟨u, rfl⟩ := convert.onto x
  rw [convert_apply] at hx
  rw [compression_apply, upperProfile_high u (by linarith)]

lemma compression_one : compression 1 = 1 :=
  compression_high 1 (by norm_num)

private lemma in_range (x) :
    compression x ∈ Ioo (1/2) 1 ↔ x ∈ Ioo (0 : ℝ) 1 :=
  compression.maps_Ioo compression_low compression_one x

def depth (x : OpenUnit) : OpenUnit :=
  let h := (in_range x.val).mpr x.prop
  ⟨compression x.val, h.1.trans' (by norm_num), h.2⟩

lemma depth_strict : StrictMono depth := fun _ _ h => compression.strict h

lemma depth_range : range depth = Ioi halfDepth := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((in_range y.val).mpr y.prop).1
  · intro h
    obtain ⟨y, hy⟩ := compression.onto x.val
    exact ⟨⟨y, (in_range y).mp (by rw [hy]; exact ⟨h, x.prop.2⟩)⟩, Subtype.ext hy⟩

lemma depth_high (x : OpenUnit) (hx : 3/4 ≤ x.val) : depth x = x :=
  Subtype.ext (compression_high x.val hx)

lemma depth_deep_true (x) :
    depth (deep true x) = deep true (upperProfile.bandMap x) :=
  Subtype.ext (compression_apply x.val)

lemma depth_deep (b x) :
    depth (deep b x) = deep b ((sideAttachment b).profile.bandMap x) := by
  cases b
  · obtain ⟨x, rfl⟩ := Band.reflect.surjective x
    rw [show deep false (Band.reflect x) = _ from deep_reflect true x, depth_deep_true]
    change _ = deep false (upperProfile.reversal.bandMap _)
    rw [CollarProfile.bandMap_reversal]
    exact (deep_reflect true _).symm
  · exact depth_deep_true x

end

end OAI.Geometry.Skein.SeamGrammar.AttachmentProfiles
