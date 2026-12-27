module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FrameHue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MoreOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorSplit

/-!
# Scalar pane splits

The cap for the tuned comparison does not move when adjoining
plain spectators. Both restriction comparisons satisfy peel
squares. Hence the peel in pane gauge **equals** the rectangle
peel.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {X Y : Ribbon} {D : C.R.Rect}
  (h : More C X D Y)
include h

lemma lit (u : X.Lit C) : Y.Lit C :=
  ⟨h.tgt,h.leaves.trans u.leaves,h.coeff.trans u.scalar⟩

lemma readCell (v k l a) :
    (Y.wireData C).readCell v k l a =
      ((X.wireData C).readCell v k l a).attach C.R.ref (C.plainCell D) := by
  rw [TreeWireData.readCell,TreeWireData.readCell,h.cellE]
  have e : (Y.wireData C).mark v k l = (X.wireData C).mark v k l := by
    simp [TreeWireData.mark,h.root]
  rw [e]
  exact TCell.ext rfl (by simp) rfl

lemma bridge_peel (v k l) :
    Dress.Peel (X.bridge C v k l) (C.plain D) (Y.bridge C v k l) :=
  ⟨h.src.bridge ..,h.plain.valid,h.tgt.bridge ..,h.disjoint,rfl,
    by unfold Ribbon.bridge; rw [h.frameCap]; exact h.readCell ..⟩

variable (u : X.Lit C) (v : Place ℚ) (k l : ℝ)

lemma lit_peel : Dress.Peel (u.dress v k l) (C.plain D) ((h.lit u).dress v k l) :=
  ⟨u.valid_dress ..,h.plain.valid,(h.lit u).valid_dress ..,h.disjoint,rfl,h.cellB ..⟩

lemma lit_split :
    Dress.peel (u.dress v k l) (C.plain D) ((h.lit u).dress v k l) =
      Dress.peel (C.plain (X.frameRect C v k l)) (C.plain D)
        (C.plain (Y.frameRect C v k l)) := by
  let A := h.lit_peel u v k l
  let B := (u.plain ..).peel h.plain (h.frameRect v k l)
  let Z := h.bridge_peel v k l
  have a := A.res_left Z (h.src.band_bridge ..)
  have b := B.res_left Z (u.bridge ..)
  erw [(h.lit u).fixed,u.fixed] at a
  have := ((h.lit u).iso_bridge v k l).isIso
  refine A.tight.ext B.tight ((cancel_mono
    ((C.plain (Y.frameRect C v k l)).res (Y.bridge C v k l))).mp ?_)
  exact ((congrArg (_ ≫ ·) a).trans (A.tight.hom_map _ A.cross A.x.over _ A.y.over.id)).trans
    (((congrArg (_ ≫ ·) b).trans (B.tight.hom_map _ B.cross B.x.over _ B.y.over.id)).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
