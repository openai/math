module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mask

/-!
# Transport and clopen masks

Masks themselves are transports by indicator motions.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace

namespace BSD.P3.Pane
open SharedCat P2 Rect

variable {C : Type*} [Category* C] {W : Pole ⥤ C}
variable {v : Place ℚ} {S T : Pane v} {a b : LocallyConstant (PlaceOver v) (Motion W W)}

lemma Allows.trim (h : S.Allows T a) (U : Clopens (PlaceOver v)) :
    (S.trim U).Allows (T.trim U) a := by
  refine ⟨Set.inter_subset_inter_left _ h.subset, fun x hx => ?_⟩
  simpa only [room, trim_hi, Pole.inf_apply, Pole.sub_apply, trim_lo_lab, _root_.ite_eq_left (show x ∈ U from hx.2)]
    using h.fee x hx.1

variable [Preadditive C]

lemma Allows.indicator (h : S.Allows T a) (U : Clopens (PlaceOver v)) :
    S.Allows T (a.indicator U.isClopen) := by
  refine ⟨h.subset, fun x hx => ?_⟩
  by_cases h' : x ∈ (U : Set (PlaceOver v))
  · rw [LocallyConstant.indicator_of_mem _ _ h']
    exact h.fee x hx
  · rw [LocallyConstant.indicator_of_notMem _ _ h']
    exact .zero

variable (hW : Binary 0 W)
include hW

@[reassoc]
lemma transport_proj (h : S.Allows T a) (U : Clopens (PlaceOver v)) :
    S.transport T a ≫ T.proj W U = S.transport (T.trim U) a :=
  transport_move hW h (T.canMove_trim U)

@[reassoc]
lemma proj_transport (U : Clopens (PlaceOver v)) (h : (S.trim U).Allows T a) :
    S.proj W U ≫ (S.trim U).transport T a = S.transport T a :=
  move_transport hW (S.canMove_trim U) h

@[reassoc]
lemma transport_proj_naturality (h : S.Allows T a) (U : Clopens (PlaceOver v)) :
    S.transport T a ≫ T.proj W U =
      S.proj W U ≫ (S.trim U).transport (T.trim U) a := by
  rw [transport_proj hW h, proj_transport hW U (h.trim U)]

@[reassoc]
lemma incl_transport (h : S.Allows T a) (U : Clopens (PlaceOver v)) :
    S.incl W U ≫ S.transport T a =
      (S.trim U).transport (T.trim U) a ≫ T.incl W U := by
  apply proj_ext hW U
  · rw [Category.assoc, Category.assoc, (sums hW T U).ll, Category.comp_id,
      transport_proj_naturality hW h, ← Category.assoc, (sums hW S U).ll, Category.id_comp]
  · rw [Category.assoc, Category.assoc, (sums hW T U).lr, comp_zero,
      transport_proj_naturality hW h, ← Category.assoc, (sums hW S U).lr, zero_comp]

@[reassoc]
lemma transport_mask_naturality (h : S.Allows T a) (U : Clopens (PlaceOver v)) :
    S.transport T a ≫ T.mask W U = S.mask W U ≫ S.transport T a := by
  rw [mask, mask, transport_proj_naturality_assoc hW h, Category.assoc, incl_transport hW h]

omit hW in
/-- If `a` is allowed only on a clopen subregion, its indicator is allowed
on the whole target. -/
lemma Allows.extension (U : Clopens (PlaceOver v)) (sub : T.region ⊆ S.region)
    (h : S.Allows (T.trim U) a) :
    S.Allows T (a.indicator U.isClopen) := by
  refine ⟨sub, fun x hx => ?_⟩
  by_cases h' : x ∈ U
  · rw [LocallyConstant.indicator_of_mem _ _ h']
    simpa [room, trim_lo_lab, h'] using h.fee x ⟨hx,h'⟩
  · rw [LocallyConstant.indicator_of_notMem _ _ h']
    exact .zero

@[reassoc]
lemma transport_incl (U : Clopens (PlaceOver v)) (sub : T.region ⊆ S.region)
    (h : S.Allows (T.trim U) a) :
    S.transport (T.trim U) a ≫ T.incl W U = S.transport T (a.indicator U.isClopen) := by
  apply proj_ext hW U
  · rw [Category.assoc, (sums hW T U).ll, Category.comp_id,
      transport_proj hW (h.extension U sub)]
    exact transport_congr hW h (fun x hx => (a.indicator_of_mem _ hx.2).symm)
  · rw [Category.assoc, (sums hW T U).lr, comp_zero,
      transport_proj hW (h.extension U sub)]
    rw [← transport_zero hW ((T.canMove_trim Uᶜ).sub.trans sub)]
    exact transport_congr hW (.zero ((T.canMove_trim Uᶜ).sub.trans sub))
      (fun x hx => (a.indicator_of_notMem _ hx.2).symm)

@[reassoc]
lemma transport_mask (h : S.Allows T a) (U : Clopens (PlaceOver v)) :
    S.transport T a ≫ T.mask W U = S.transport T (a.indicator U.isClopen) := by
  rw [mask, transport_proj_assoc hW h,
    transport_incl hW U h.subset (h.post (T.canMove_trim U))]

@[reassoc]
lemma mask_transport (h : S.Allows T a) (U : Clopens (PlaceOver v)) :
    S.mask W U ≫ S.transport T a = S.transport T (a.indicator U.isClopen) := by
  rw [← transport_mask_naturality hW h, transport_mask hW h]

lemma transport_indicator_one (S : Pane v) (U : Clopens (PlaceOver v)) :
    S.transport (W := W) S (LocallyConstant.indicator 1 U.isClopen) = S.mask W U := by
  rw [← transport_mask hW (.refl S), transport_one_self hW, Category.id_comp]

end BSD.P3.Pane

end OAI.NumberTheory.BirchSwinnertonDyer
