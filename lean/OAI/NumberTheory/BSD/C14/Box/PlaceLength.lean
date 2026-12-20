module

public import OAI.NumberTheory.BSD.C14.Box.Place
public import OAI.NumberTheory.BSD.C14.Box.Stretch
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
import OAI.NumberTheory.BSD.C14.Dual.Tensor

/-!
# Local dual box lengths

The product rule when one side is the specialization of a generic cut.
Uses quotient-volume multiplication at fixed duration.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.AC

variable {A : AC} [A.Tensor]

namespace BarePlace

variable (v : A.BarePlace) [v.IsMonoidal] (t : ℝ) (B D : A.Bundle)

theorem dcutK_dbox (U : (v.RL t B).DCut) (V : (v.RL t D).DCut) :
    v.dcutK t (B ⊗ᵦ D) (v.dbox t B D U V) =
      (v.tensK t B D).hom.dmap (v.dcutK t B U ⊗ᵈ v.dcutK t D V) := by
  obtain ⟨X, rfl⟩ := (v.dwrapR t B).surjective U
  obtain ⟨Y, rfl⟩ := (v.dwrapR t D).surjective V
  rw [dbox_wrap]
  rfl

omit [A.Tensor] [v.IsMonoidal] in
theorem len_dcut_nonpos {t : ℝ} (h : t ≤ 0) (B : A.Bundle) (U : (v.RL t B).DCut) :
    len U = 0 := by
  apply le_antisymm _ (DCut.len_nonneg U)
  simpa only [vol_RL, max_eq_right h, zero_mul] using DCut.len_le_vol U

end BarePlace

open BarePlace

namespace Place

variable [EvalGap] (v : A.Place)

theorem point_dbox [A.TorsionComplete] (t : ℝ) (ht : 0 < t) (B D : A.Bundle)
    (U : (v.RL t B).DCut) (V : (v.RL t D).DCut) :
    (v.point t ht).dbox B D (v.dcutK t B U) (v.dcutK t D V) =
      v.dcutK t (B ⊗ᵦ D) (v.dbox t B D U V) :=
  (v.dcutK_dbox ..).symm

variable (t : ℝ) (B D : A.Bundle)

theorem len_dbox_dspec_left (X : B.DCut) (V : (v.RL t D).DCut) :
    len (v.dbox t B D (v.dspec t B X) V) = len X * len V := by
  rcases le_or_gt t 0 with h | h
  · rw [v.len_dcut_nonpos h, v.len_dcut_nonpos h D, mul_zero]
  rw [← div_left_inj' h.ne', ← BarePlace.len_dcutK, BarePlace.dcutK_dbox,
    Iso.len_dmap, DCut.len_tens_eq_vol,
    ofDual_dcutK, ofDual_dspec, cutK_specL,
    vol_specK_quot_tens v h, Cut.vol_quot, Cut.vol_quot,
    vol_RK _ h, len_specK v h, ← DCut.len_def, len_dcutK,
    mul_div_assoc, DCut.len_def X]
  rfl

theorem len_dbox_dspec_right (U : (v.RL t B).DCut) (Y : D.DCut) :
    len (v.dbox t B D U (v.dspec t D Y)) = len U * len Y := by
  rw [← BarePlace.dbox_braid, ← AddFun.mapIso_hom, Iso.len_dmap,
    len_dbox_dspec_left, mul_comm]

theorem len_dbox_top_left (V : (v.RL t D).DCut) :
    len (v.dbox t B D ⊤ V) = B.rank * len V := by
  rw [← v.dspec_top, len_dbox_dspec_left, DCut.len_top]
  rfl

theorem len_dbox_top_right (U : (v.RL t B).DCut) :
    len (v.dbox t B D U ⊤) = len U * D.rank := by
  rw [← v.dspec_top, len_dbox_dspec_right, DCut.len_top]
  rfl

theorem stretch_dbox_dspec_left (X : B.DCut) :
    BoxStretch (len X) (v.dbox t B D (v.dspec t B X)) :=
  BoxStretch.of_inf_len (v.dbox_inf_right t B D _) (v.len_dbox_dspec_left t B D X)

theorem stretch_dbox_dspec_right (Y : D.DCut) :
    BoxStretch (len Y) (fun U => v.dbox t B D U (v.dspec t D Y)) :=
  BoxStretch.of_inf_len (fun _ _ => v.dbox_inf_left ..)
    (fun _ => by rw [len_dbox_dspec_right, mul_comm])

theorem stretch_dbox_top_left : BoxStretch B.rank (v.dbox t B D ⊤) := by
  have h := v.stretch_dbox_dspec_left t B D ⊤
  rw [DCut.len_top, dspec_top] at h
  exact h

theorem stretch_dbox_top_right :
    BoxStretch D.rank (fun U => v.dbox t B D U ⊤) := by
  have h := v.stretch_dbox_dspec_right t B D ⊤
  rw [DCut.len_top, dspec_top] at h
  exact h

variable (B' D' : A.Bundle) (f : B.obj ⟶ₒ B'.obj) (g : D.obj ⟶ₒ D'.obj)

theorem dmap_red_tens_id_dbox_dspec (U : (v.RL t B').DCut) (Y : D.DCut) :
    ((v.redL t).map (f ⊗ₕ D.obj.id)).dmap (v.dbox t B' D U (v.dspec t D Y)) =
      v.dbox t B D (((v.redL t).map f).dmap U) (v.dspec t D Y) := by
  refine (v.stretch_dbox_dspec_right t B D Y).dmap_eq
    (v.stretch_dbox_dspec_right t B' D Y) _ _ (v.dbox_bot_left ..) ?_ _ ?_
  · rw [v.dker_red_tens_id t B D B', ← dbox_inf, top_inf_eq, inf_top_eq]
  · simpa only [AddFun.map_id, Hom.id_dmap] using
      v.dmap_red_tens_dbox_le t B D B' D f D.obj.id U (v.dspec t D Y)

theorem dmap_red_id_tens_dbox_dspec (X : B.DCut) (V : (v.RL t D').DCut) :
    ((v.redL t).map (B.obj.id ⊗ₕ g)).dmap (v.dbox t B D' (v.dspec t B X) V) =
      v.dbox t B D (v.dspec t B X) (((v.redL t).map g).dmap V) := by
  refine (v.stretch_dbox_dspec_left t B D X).dmap_eq
    (v.stretch_dbox_dspec_left t B D' X) _ _ (v.dbox_bot_right ..) ?_ _ ?_
  · rw [v.dker_red_id_tens t B D D', ← dbox_inf, top_inf_eq, inf_top_eq]
  · simpa only [AddFun.map_id, Hom.id_dmap] using
      v.dmap_red_tens_dbox_le t B D B D' B.obj.id g (v.dspec t B X) V

end Place
end OAI.NumberTheory.BSD.AC
