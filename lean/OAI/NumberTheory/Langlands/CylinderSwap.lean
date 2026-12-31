module

public import OAI.NumberTheory.Langlands.LMS.Stage.Cylinders
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.ArrowSys.ArrowBasic

/-!
# Swapping adjacent cylinders
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
variable {C : Ac.{0}} [Tensor C] [Rows C]

namespace Rows
variable {g h : Grade C}

def blockFlip (X : block g) (Y Z : block h) :
    IsoA (blockTensor (g*h) h (blockTensor g h X Y) Z)
      (blockTensor (g*h) h (blockTensor g h X Z) Y) :=
  (blockSub _).liftIso (tSwapRight X.1 Y.1 Z.1)

theorem blockFlip_nat {X X' : block g} {Y Y' Z Z' : block h}
    (f : Mor X X') (s : Mor Y Y') (t : Mor Z Z') :
    (blockTensor (g*h) h).map ((blockTensor g h).map f s) t ≫ₐ (blockFlip X' Y' Z').hom =
      (blockFlip X Y Z).hom ≫ₐ (blockTensor (g*h) h).map ((blockTensor g h).map f t) s :=
  tSwapRight_nat ((blockIncl g).map f) ((blockIncl h).map s) ((blockIncl h).map t)

theorem blockFlip_invol (X : block g) (Y Z : block h) :
    (blockFlip X Y Z).hom ≫ₐ (blockFlip X Z Y).hom = aid _ :=
  tSwapRight_invol X.1 Y.1 Z.1

def blockFlipAT (g) (Y Z : block h) :
    AT (((blockTensor g h).right Y).seq ((blockTensor (g*h) h).right Z))
      (((blockTensor g h).right Z).seq ((blockTensor (g*h) h).right Y)) where
  app X := (blockFlip X Y Z).hom
  natural f := blockFlip_nat f (aid Y) (aid Z)

end Rows
namespace LMS.Blocks

open Rows Arrows

private def flip (A B D : Row C) : ((A * B) * D).Iso ((A * D) * B) :=
  ((Row.Iso.mulComm A B).mul (.refl D)).trans ((Row.Iso.mulAssoc ..).trans (.mulComm ..))

variable {g h : Grade C} {X : block g} {Y Z : block h}

private theorem flip_frame {A B D} (i : Frame X A) (j : Frame Y B) (k : Frame Z D) :
    ((i.tensor j).tensor k).mapIso ((i.tensor k).tensor j) (blockFlip X Y Z) =
      flip A B D := by
  let a := (i.tensor j).tensor k
  let b := (i.tensor k).tensor j
  let f := (blockView _).F.map (blockFlip X Y Z).hom
  have e : a.iso.hom ≫ₐ f = (flip A B D).hom ≫ₐ b.iso.hom :=
    tSwapRight_nat i.iso.hom j.iso.hom k.iso.hom
  refine Row.Iso.ext ?_
  change a.iso.hom ≫ₐ f ≫ₐ b.iso.inv = _
  rw [← Mor.seq_assoc, e, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

variable {S : LMS C} (M : S.Blocks)

theorem flip_tensor (x : (M.scene g).P X) (y : (M.scene h).P Y) (z : (M.scene h).P Z) :
    (M.scene _).arrow.tr (blockFlip X Y Z) (M.tensor (M.tensor x y) z) =
      M.tensor (M.tensor x z) y := by
  rcases zero_or_frames X Z with hz | ⟨A, D, ⟨i⟩, ⟨k⟩⟩
  · exact Scene.eq_of_isZero _ (isZero_tensor_left hz) ..
  by_cases hy : IsZeroA Y
  · exact Scene.eq_of_isZero _ (isZero_tensor_right hy) ..
  obtain ⟨B, ⟨j⟩⟩ := frame hy
  obtain ⟨x, rfl⟩ := (M.bridge.pack i).surjective x
  obtain ⟨y, rfl⟩ := (M.bridge.pack j).surjective y
  obtain ⟨z, rfl⟩ := (M.bridge.pack k).surjective z
  rw [tensor_pack, tensor_pack, tensor_pack, tensor_pack,
    ← SceneBridge.pack_act _ _ ((i.tensor k).tensor j), flip_frame,
    flip, S.act_trans, S.act_mul, S.act_refl, S.act_mulComm,
    S.act_trans, S.act_mulAssoc, S.act_mulComm]

theorem flip_left (x : (M.scene g).P X) (Y Z : block h) :
    (M.scene _).arrow.tr (blockFlip X Y Z)
      (M.left (g*h) Z (M.left g Y x)) =
      M.left (g*h) Y (M.left g Z x) :=
  M.flip_tensor x 0 0

theorem flip_right (X : block g) (y : (M.scene h).P Y) (Z : block h) :
    (M.scene _).arrow.tr (blockFlip X Y Z)
      (M.left (g*h) Z (M.right X h y)) =
      M.right ((blockTensor g h) X Z) h y :=
  (M.flip_tensor 0 y 0).trans (by rw [M.tensor_zero_zero]; rfl)

end LMS.Blocks
namespace LMS.Stage

open Rows Arrows
variable {I : Type} {n : I → ℝ} [AtlasTheory] (U : Stage C n)

theorem flip_sends (g) {h} (Y Z : block h) :
    ((U.leftCyl g Y).seq (U.leftCyl (g*h) Z)).Sends
      ((U.leftCyl g Z).seq (U.leftCyl (g*h) Y)) (blockFlipAT g Y Z) where
  gen x := (ArrowSys.tr_eq .. |>.mp (U.generic.flip_left x Y Z)).1
  loc i _ x := (ArrowSys.tr_eq .. |>.mp ((U.place i).flip_left x Y Z)).1

end LMS.Stage
end OAI.NumberTheory.Langlands
