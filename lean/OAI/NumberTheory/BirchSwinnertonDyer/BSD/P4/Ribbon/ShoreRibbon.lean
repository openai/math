module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BufferCtrl

/-! # Tides on ribbons -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound


open Wide

namespace Ribbon

variable {C : Context} {X : Ribbon}

namespace Valid
variable (h : X.Valid C) (Y : Primary)

include h in
lemma beta_strict (q) :
    (bres C (X.prim Y q) (X.betti Y.obj)).StrictIso :=
  .of_inv (bettiOut_fits h Y q) (bettiIn_fits h Y q)
    (bettiIso h Y q).hom_inv_id (bettiIso h Y q).inv_hom_id

/-- Gauge choices are precisely the ribbon frames. -/
@[instance_reducible]
def tide : XTide (V := Place ℚ) (.infinite ()) (Log.Raw C.R.A) where
  X q := (X.prim Y q).wide C
  split q := isSplit _ _
  frame q := (X.prim Y q).frame C
  inc {q r} _ := res C (X.prim Y q) (X.prim Y r)
  fits e := primary_le_fits h e Y
  inc_refl q := res_self (h.tag _)
  inc_inc e f := (primary_le_link h e Y).comp (primary_le_link h f Y)
  port := {
    B := (X.betti Y.obj).arch C
    beta q := bres C (X.prim Y q) (X.betti Y.obj)
    fits q := (h.beta_strict Y q).fits
    regular q := (h.beta_strict Y q).app
    comm {q r} e := by
      change (res C _ _).localMap _ ≫ _ = _
      rw [(primary_le_link h e Y).band_res]
      exact (primary_le_link h e Y).band.comp (bettiOut_link h Y r)
  }
  basis := ((X.betti Y.obj).frame C).band _

variable (q r : ℝ)

lemma inv_betaBand (k l) :
    inv ((h.tide Y).port.betaBand q k l) =
      (bres C (X.betti Y.obj) (X.prim Y q)).app
        ((bettiIn_fits h Y q).refl k)
        ((bettiIn_fits h Y q).refl l) :=
  IsIso.inv_eq_of_hom_inv_id <|
    Band.Hom.app_cancel (bettiIso h Y q).hom_inv_id ..

lemma tide_inc (e : q ≤ r) : (h.tide Y).inc e = res C (X.prim Y q) (X.prim Y r) := rfl

lemma tide_beta : (h.tide Y).port.beta q = bres C (X.prim Y q) (X.betti Y.obj) := rfl

end Valid

namespace Ctrl

variable {I : Type} {u : I → ℝ} {X : I → Ribbon} (h : Ctrl C u X) (Y : Primary)


theorem tide_tame :
    XTide.Tame C.tame Place.sizeR u (fun i => (h.valid i).tide Y) := by
  intro J w r e
  have hs := (boost_poly w).and e.boost
  refine { frame := ?_, inc := ?_, basis := ?_, beta := ?_, inv := ?_ }
  · intro q mq
    obtain ⟨_,⟨l,k⟩,b⟩ := (hs.and mq.boost).exists
    exact (((h.reindex r k).prim Y b).frame_tame.mono l).here
  · intro q t mq mt hqt
    obtain ⟨_,⟨l,k⟩,b,c⟩ := (hs.and (mq.boost.and mt.boost)).exists
    exact (((h.reindex r k).primary_le_tame b c hqt Y).mono l).here
  · obtain ⟨_,l,k⟩ := hs.exists
    exact ((((h.reindex r k).betti Y.obj).frame_tame.band (.const ..)).mono l).here
  · intro q mq
    obtain ⟨_,⟨l,k⟩,b⟩ := (hs.and mq.boost).exists
    exact (((h.reindex r k).bettiOut_tame Y b).mono l).here

  · intro q a b mq ma mb len
    obtain ⟨_,⟨l,k⟩,c,bw⟩ := (hs.and (mq.boost.and (boost_lin w))).exists
    exact (((h.reindex r k).bettiIn_short Y c (ma.mono bw.poly)
      (mb.mono bw.poly) (len.mono bw.poly)).mono l).congr fun i =>
      ((h.valid (r i)).inv_betaBand Y _ _ _).symm

end Ctrl

namespace Geo

variable {I : Type} {v : I → ℝ} {X : I → Ribbon} (h : Geo v X)
include h

theorem tide_width (hv : ∀ i, (X i).Valid C)
    (card : ExpLin v (fun i => (X i).leaves.card)) (Y : Primary) :
    XTide.Width v (fun i => (hv i).tide Y) := by
  intro J w r e q mq
  have b := (h.reindex r e).prim Y mq
  exact ⟨b.ceil ((card.comp r).mono e) _, b.floor ((card.comp r).mono e) _⟩

end Geo

end Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
