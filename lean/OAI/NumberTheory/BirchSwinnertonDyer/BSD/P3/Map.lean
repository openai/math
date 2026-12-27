module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Arc

/-! Compatibility with mapping and natural transformations. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3

open P2 Rect SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]

namespace Lens

variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] [IsOrderedAddMonoid P]
variable {S : Lens P} {V W : P ⥤ C} (hV : Binary 0 V) (hW : Binary 0 W)
variable {p : P}
include hV

set_option backward.isDefEq.respectTransparency false in
lemma map_project (hp : S.Fits p) (g : S.top ≤ p) :
    F.map (S.project V p) = S.project (V ⋙ F) p := by
  have h := hV.post F
  obtain ⟨l,r⟩ := project_spec hV hp g
  obtain ⟨l',r'⟩ := project_spec h hp g
  apply (duo h hp g).desc_ext
  · rw [l']
    change F.map (V.go _) ≫ _ = _
    rw [← F.map_comp, l, F.map_id]
    rfl
  · rw [r']
    change F.map (V.go _) ≫ _ = _
    rw [← F.map_comp, r, F.map_zero]

lemma map_read (hp : S.Fits p) :
    F.map (S.read V p) = S.read (V ⋙ F) p := by
  rw [read, F.map_comp, map_project F hV (hp.sup S.fits_top) le_sup_right]
  rfl

lemma Cover.map_inc {T : Lens P} (h : S.Cover T p) :
    F.map (h.inc V) = h.inc (V ⋙ F) := by
  have fit : h.piece.Fits S.top := h.matches_piece.reverse
  rw [inc, F.map_comp, map_read F hV fit]
  rfl

include hW

@[reassoc]
lemma nat_read (η : V ⟶ W) (hp : S.Fits p) :
    η.app p ≫ S.read W p = S.read V p ≫ η.app S.top := by
  let q := p ⊔ S.top
  have hq : S.Fits q := hp.sup S.fits_top
  have tame : V.go (sub_le_self q S.nonneg) ≫ η.app q ≫ S.read W q = 0 := by
    rw [η.go_naturality_assoc, go_read hW hq, read_zero hW hq.blind_sub, comp_zero]
  have eqn := factor hV hq le_sup_left le_sup_right _ tame
  rw [η.go_naturality_assoc, η.go_naturality_assoc, go_read hW hq, go_read hW hq,
    read_top hW, Category.comp_id] at eqn
  exact eqn.symm

@[reassoc]
lemma Cover.nat_inc {T : Lens P} (η : V ⟶ W) (h : S.Cover T p) :
    η.app S.top ≫ h.inc W = h.inc V ≫ η.app p := by
  have fit : h.piece.Fits S.top := h.matches_piece.reverse
  rw [inc, inc, nat_read_assoc hV hW η fit, Category.assoc, η.go_naturality]

end Lens

namespace Pane

open TopologicalSpace

variable {V W : Pole ⥤ C} (hV : Binary 0 V) (hW : Binary 0 W)
variable {v : Place ℚ} {S T : Pane v} {p : Pole} {U : Clopens (PlaceOver v)} {a b c d : ℝ}

include hW

lemma map_read (hp : S.Fits p) :
    F.map (S.read W p) = S.read (W ⋙ F) p :=
  Lens.map_read F hW hp.lens

lemma map_move (h : S.CanMove 0 T) :
    F.map (S.move T W) = S.move T (W ⋙ F) :=
  map_read F hW (h.below' S.below_τ).fits

lemma map_proj :
    F.map (S.proj W U) = S.proj (W ⋙ F) U :=
  map_move F hW (canMove_trim _ _)

lemma map_incl :
    F.map (S.incl W U) = S.incl (W ⋙ F) U :=
  Lens.Cover.map_inc F hW (trim_cover _ _)

lemma map_mask :
    F.map (S.mask W U) = S.mask (W ⋙ F) U := by
  rw [mask, F.map_comp, map_proj F hW, map_incl F hW]
  rfl

lemma map_crop : F.map (crop v W a b c d) = crop v (W ⋙ F) a b c d := by
  rw [crop, F.map_comp, map_read F hW (below_band _ (min_le_left ..)).fits,
    Lens.map_read F hW (mid_fit _)]
  rfl

lemma map_onPane {k : Pole} (f : Sat V W k) (h : S.CanMove k T) :
    F.map (f.onPane S T) = (f.map F).onPane S T := by
  rw [Sat.onPane, F.map_comp, map_read F hW (h.below S.below_τ).fits]
  rfl

include hV
variable (η : V ⟶ W)

@[reassoc]
lemma nat_read (hp : S.Fits p) :
    η.app p ≫ S.read W p = S.read V p ≫ η.app S.τ :=
  Lens.nat_read hV hW η hp.lens

@[reassoc]
lemma nat_move (h : S.CanMove 0 T) :
    η.app S.τ ≫ S.move T W = S.move T V ≫ η.app T.τ :=
  nat_read hV hW η (h.below' S.below_τ).fits

@[reassoc]
lemma nat_proj :
    η.app S.τ ≫ S.proj W U = S.proj V U ≫ η.app (S.trim U).τ :=
  nat_move hV hW η (canMove_trim _ _)

@[reassoc]
lemma nat_incl :
    η.app (S.trim U).τ ≫ S.incl W U = S.incl V U ≫ η.app S.τ :=
  Lens.Cover.nat_inc hV hW η (trim_cover _ _)

@[reassoc]
lemma nat_mask :
    η.app S.τ ≫ S.mask W U = S.mask V U ≫ η.app S.τ := by
  rw [mask, mask, nat_proj_assoc hV hW, nat_incl hV hW, Category.assoc]

@[reassoc]
lemma nat_crop :
    η.app (band v a b).τ ≫ crop v W a b c d = crop v V a b c d ≫ η.app (band v c d).τ := by
  rw [crop, crop, nat_read_assoc hV hW η (below_band _ (min_le_left ..)).fits,
    Lens.nat_read hV hW η (mid_fit _), Category.assoc]

end Pane
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
