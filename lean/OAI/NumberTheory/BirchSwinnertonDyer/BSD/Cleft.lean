module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SplitForm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Vol
open P2.Box
namespace Lat
variable {P : Probe.{0}} [P.Saturated] {X Y Z : Lat P}

lemma zero_disc_iff (X : Lat P) : IsZero X.disc ↔ IsZero X := by
  constructor
  · intro h
    rw [IsZero.iff_id_eq_zero]
    have e := (IsZero.iff_id_eq_zero _).mp ((Form.isZero_iff X.form).mpr h)
    exact hom_ext (Ban.hom_ext (congrArg Form.tgtMap e))
  · intro h
    rw [IsZero.iff_id_eq_zero]
    rw [← cancel_mono X.incl]
    have e := congrArg Hom.arch ((IsZero.iff_id_eq_zero _).mp h)
    replace e := congrArg Ban.Hom.hom e
    simpa using congrArg (X.incl ≫ ·) e

variable {l : X ⟶ Z} {r : Y ⟶ Z}

lemma of_sum_disc (hl : l.Integral) (hr : r.Integral)
    (h : IsSum (l.disc hl) (r.disc hr)) :
    ∃ H : IsSum l r, HasDisc Z X H.fst.arch h.fst := by
  have w : IsSum (l.form hl) (r.form hr) := by
    rw [isSum_iff,← Form.isIso_srcMap_iff]
    let G := Form.srcFunctor P
    have := preservesBinaryBiproducts_of_preservesBinaryProducts G
    change IsIso (G.map _)
    rw [← biprod.mapBiprod_hom_desc]
    have : IsIso (biprod.desc (G.map (l.form hl)) (G.map (r.form hr))) :=
      isSum_iff.mp h
    infer_instance
  obtain ⟨p,q,a,b,c,d,e⟩ := w
  have r₁ : l ≫ invoke p = 𝟙 _ := hom_ext (Ban.hom_ext (congrArg Form.tgtMap a))
  have r₂ : r ≫ invoke p = 0 := hom_ext (Ban.hom_ext (congrArg Form.tgtMap c))
  have H : IsSum l r := ⟨invoke p, invoke q, r₁,
    hom_ext (Ban.hom_ext (congrArg Form.tgtMap b)), r₂,
    hom_ext (Ban.hom_ext (congrArg Form.tgtMap d)),
    hom_ext (Ban.hom_ext (congrArg Form.tgtMap e))⟩
  have x : H.fst = invoke p :=
    H.ext (H.left_fst.trans r₁.symm) (H.right_fst.trans r₂.symm)
  have y : h.fst = Form.srcMap p :=
    h.ext (h.left_fst.trans (congrArg Form.srcMap a).symm)
      (h.right_fst.trans (congrArg Form.srcMap c).symm)
  refine ⟨H, ?_⟩
  rw [x,y]
  exact (Form.comm p).symm

end Lat
end BSD.P3.Vol

namespace BSD.P2.Realization
open P3 P3.Vol Box Probe Probe.Stone Privacy Subobject SharedCat

structure Cleft (R : Realization) (D : R.Rect) (S T : R.B.Privacy) (s t : ℝ) : Prop where
  l : S ≤ R.rect D
  r : T ≤ R.rect D
  apart : S ⊓ T = R.q
  ws : S.Width R.q s
  wt : T.Width R.q t
  mass : R.vol D = s+t

namespace Cleft
variable {R : Realization} {D : R.Rect} {S T : R.B.Privacy} {s t : ℝ} (h : R.Cleft D S T s t)
include h

lemma symm : R.Cleft D T S t s :=
  ⟨h.r,h.l,(inf_comm ..).trans h.apart,h.wt,h.ws,h.mass.trans (add_comm ..)⟩

lemma quiet : R.q ≤ S := h.apart.ge.trans inf_le_left

lemma labels_apart (M : Type) [AddCommGroup M] :
    S.up.group R.q.up M ⊓ T.up.group R.q.up M = ⊥ := by
  rw [← group_inf (up_mono h.symm.quiet), ← up_inf, h.apart,group_self]

lemma join_fin (M : Type) [AddCommGroup M] [Finite M] :
    S.group R.q M ⊔ T.group R.q M = (R.rect D).group R.q M := by
  have plus := esize_inf_add_esize_sup (S.group R.q M) (T.group R.q M)
  rw [← group_inf h.symm.quiet, h.apart, group_self,esize_bot,zero_add,
    h.ws.esize_group,h.wt.esize_group] at plus
  apply eq_of_le_of_esize_le (sup_le (group_mono h.l) (group_mono h.r))
  · rw [plus,(R.rect_width _).esize_group,← vol,h.mass,add_mul]
    exact ENNReal.ofReal_add_le
  · rw [plus]; finiteness

lemma join_int : S.up.group R.q.up ℤ ⊔ T.up.group R.q.up ℤ = R.labels D ℤ := by
  apply (R.rect_width D).up_add_int h.ws h.wt
  apply le_antisymm (sup_le (group_mono h.l) (group_mono h.r))
  rw [← part_le_iff,part_sup]
  apply split_integral h.ws h.symm.quiet
  intro m _
  rw [together, ← part_sup, h.join_fin (ZMod m), ← part_pull,part_le_iff]
  exact group_le_pull _

abbrev zLeft : S.Z R.q ⟶ (R.V D).disc :=
  ofLE _ _ (group_mono (up_mono h.l))

lemma zSum : IsSum h.zLeft h.symm.zLeft := by
  let j : (R.V D).disc ⟶ _ := R.embed D EW.Z
  let d := biprod.desc h.zLeft h.symm.zLeft
  let a := (S.up.group R.q.up ℤ).arrow
  let b := (T.up.group R.q.up ℤ).arrow
  have e : d ≫ j = biprod.desc a b := by
    apply biprod.hom_ext' <;> simp only [d,biprod.inl_desc_assoc,biprod.inr_desc_assoc,
      biprod.inl_desc,biprod.inr_desc] <;> exact ofLE_arrow ..
  rw [isSum_iff,isIso_iff_mono_and_epi]
  have : Mono (biprod.desc a b) :=
    disjoint_iff_mono_desc.mp (disjoint_iff.mpr (h.labels_apart ℤ))
  refine ⟨mono_of_mono_fac e, ?_⟩
  change Epi d
  have : Mono j := inferInstanceAs (Mono (R.embed D EW.Z))
  rw [← image_eq_top_iff, ← top_le_iff, ← push_le_push_iff j, push_top,
    ← push_top d,← Subobject.push_comp,push_top,e]
  rw [← sup_eq_image_desc,h.join_int,image_le_iff,factors_iff]
  exact ⟨𝟙 _,Category.id_comp _⟩

abbrev src := S.up.lattice (up_mono h.quiet) (quantized_up h.quiet h.ws)

abbrev leg : h.src ⟶ R.V D :=
  latticeMap (up_mono h.l) _ _ _

lemma sum_disc :
    ∃ H : IsSum h.leg h.symm.leg, Lat.HasDisc _ _ H.fst.arch h.zSum.fst := by
  have k : h.leg.Integral := latticeMap_integral ..
  have l : h.symm.leg.Integral := latticeMap_integral ..
  have key {u : h.src.disc ⟶ _} {v : h.symm.src.disc ⟶ _}
      (eu : h.leg.disc k = u) (ev : h.symm.leg.disc l = v) (H : IsSum u v) :
      ∃ H' : IsSum h.leg h.symm.leg, Lat.HasDisc _ _ H'.fst.arch H.fst := by
    subst u v
    exact Lat.of_sum_disc _ _ H
  exact key (latticeMap_disc ..) (latticeMap_disc ..) h.zSum

lemma sum : IsSum h.leg h.symm.leg := h.sum_disc.choose

def gate : R.V D ⟶ R.V D := h.sum.fst ≫ h.leg

lemma leg_gate : h.leg ≫ h.gate = h.leg := by
  rw [gate,h.sum.left_fst_assoc]

lemma other_gate : h.leg ≫ h.symm.gate = 0 := by
  rw [gate]
  exact (h.symm.sum.right_fst_assoc _).trans (zero_comp ..)

lemma gates : h.gate + h.symm.gate = 𝟙 (R.V D) := by
  apply h.sum.ext
  · rw [Preadditive.comp_add,h.leg_gate,h.other_gate,add_zero,Category.comp_id]
  · have u : h.symm.leg ≫ h.gate = 0 := h.symm.other_gate
    rw [Preadditive.comp_add,u,h.symm.leg_gate,zero_add,Category.comp_id]

lemma gate_range : imageSubobject (R.archOut h.gate) ≤ S.lab R.q := by
  rw [gate,archOut,Lat.comp_arch,Ban.comp_hom,Category.assoc,image_le_iff,factors_iff]
  exact ⟨h.sum.fst.arch.hom, congrArg (_ ≫ ·) (ofLE_arrow ..).symm⟩

lemma branch : R.Branch (𝟙 (R.V D)) h.gate S T where
  apart := h.apart
  left := h.l
  right := h.r
  first := h.gate_range
  second := by
    rw [← h.gates,show R.archOut (h.gate + h.symm.gate) =
      R.archOut h.gate + R.archOut h.symm.gate from Preadditive.add_comp ..,
      add_sub_cancel_left]
    exact h.symm.gate_range

lemma factors_leg {E : R.Rect} (e : E ≤ D) (k : R.rect E ≤ S) :
    ∃ f : R.V E ⟶ h.src, f ≫ h.leg = inc R.VDiagram e :=
  ⟨latticeMap (up_mono k) _ _ _, latticeMap_comp (up_mono k) _ _ _ (up_mono h.l) _⟩

lemma action {E : R.Rect} (e : E ≤ D) :
    (R.rect E ≤ S → inc R.VDiagram e ≫ h.gate = inc R.VDiagram e) ∧
    (R.rect E ≤ T → inc R.VDiagram e ≫ h.gate = 0) := by
  constructor
  · intro k
    obtain ⟨f,u⟩ := h.factors_leg e k
    rw [← u, Category.assoc,h.leg_gate]
  · intro k
    obtain ⟨f,u⟩ := h.symm.factors_leg e k
    have v : h.symm.leg ≫ h.gate = 0 := h.symm.other_gate
    rw [← u, Category.assoc,v,comp_zero]

end Cleft
end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
