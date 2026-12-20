module
public import OAI.NumberTheory.BSD.C07.Rays.North
public import OAI.NumberTheory.BSD.C07.Rays.East
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Display
import OAI.NumberTheory.BSD.C12.BLex.Split

/-!
# Reading arbitrary lower-width lengths from the high split display

Only the high diagonal requires a display.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

noncomputable section
namespace OAI.NumberTheory.BSD.C07.Coupled.Valid

open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open RankCircuits.EC (Geo)
open scoped HeckeWeil.AR.DualLen ComplexOrder

variable [RFClosed] [AmbientAPI] [AG.stage.GradeAPI]
variable {S : ArithSys} {G E : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid)
variable {V W : Width}
include h

public lemma vol_split (hv : GoodWidthIn Y V) (hw : GoodWidthIn Z W) :
    (C.F.gen.eval (V+W)).vol = (C.V.gen.eval V ⊗ₒ C.H.gen.eval W).vol :=
  (h.box.isBox.gen.split h.parts V W hv hw).vol_eq

public lemma len_split [LexLength] [AG.EncodeAPI]
    (hv : GoodWidthIn Y V) (hw : GoodWidthIn Z W)
    {a : κ → ℚ} {c : η → ℚ} (le₁ : V ≤ C.view.wt a) (le₂ : W ≤ C.zwidth c)
    {X : C.F.gen.Cut} {U : (C.board a c).obj.DCut} (d : C.Display a c X U) :
    len (toDual (X.eval (V+W))) =
      len (((C.liftNorth V a).tens (C.liftEast W c)).send U) := by
  have ha : GoodWidthIn Y (C.view.wt a) := h.view.good_wt
  have hc : GoodWidthIn Z (C.zwidth c) := h.zvalid.good
  refine X.len_split C.V.gen C.H.gen
    (hv.mono h.parts.left) (hw.mono h.parts.right)
    (ha.mono h.parts.left) (hc.mono h.parts.right) le₁ le₂
    (h.box.isBox.gen.split h.parts V W hv hw)
    (h.box.isBox.gen.split h.parts _ _ ha hc).hom
    (h.box.isBox.gen.split_naturality h.parts V W hv hw _ _ ha hc)
    (C.yMap a).fiber (C.zMap c).fiber U ?_
  have hd := d.dmap
  rw [C.splitMap_def, h.box.boxSplitHom_eq h.parts _ _ _ ha hc (C.wt_eq a c)] at hd
  exact hd

end OAI.NumberTheory.BSD.C07.Coupled.Valid
