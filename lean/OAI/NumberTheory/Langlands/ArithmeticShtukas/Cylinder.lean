module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.BL.BLIntervalTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Comparison of generic cylinder, window cylinder and lattice cylinder. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open BF

lemma bl_iso {C : Ac.{0}} [Abel C] [TauDepth C] {A B : FB C} {d : ℝ} (hd : 0 ≤ d)
    (e : IsoA A B) (W : Sb (win d A)) :
    BL.ofSb (((win d).map e.hom).push W) = act ((bd C).iso e) (BL.ofSb W) := by
  rw [BL.ofSb_push hd]
  apply le_antisymm
  · apply (push_le _).mpr
    refine ⟨sends_act _ _,?_⟩
    simpa only [act_move,act_bd_base] using (act ((bd C).iso e)).monotone (BL.le_ofSb hd W)
  · exact (act_le _).mpr (sends_push _ _ _)

variable {N : Ac.{0}} [Tensor N]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  (F : TFun N (FB C)) {X : N} {d : ℝ}

def winCyl (Y : N) (x : Sb (win d (F X))) : Sb (win d (F (X ⊗ₒ Y))) :=
  ((win d).map (F.mul X Y).hom).push (x.tensor (⊤ : Sb (win d (F Y))))

def latCyl (Y : N) (x : BL (F X)) : BL (F (X ⊗ₒ Y)) :=
  act ((bd C).iso (F.mul X Y)) (x.tensor (BL.base (F Y)))

lemma bl_winCyl (hd : 0 ≤ d) (Y : N) (x : Sb (win d (F X))) :
    BL.ofSb (winCyl F Y x) = latCyl F Y (BL.ofSb x) := by
  rw [winCyl,bl_iso hd, BL.ofSb_tensor_top hd, latCyl]

variable [LengthComplete C] [GenericKit.{0}] [TensorMeasured (FG C)]

def genCyl (Y : N) (x : Sb (gen C (F X))) : Sb (gen C (F (X ⊗ₒ Y))) :=
  (F.seq (genT C)).wireSys.ten.cyl Y x

lemma genCyl_eq (Y : N) (x : Sb (gen C (F X))) :
    genCyl F Y x =
      ((gen C).map (F.mul X Y).hom).push (x.tensor (⊤ : Sb (gen C (F Y)))) := by
  erw [Sb.tensor_top]
  rw [← Mor.aid_seq ((gen C).map _)]
  rfl

lemma genRed_cyl (Y : N) (x : Sb (gen C (F X))) :
    genRed d (genCyl F Y x) = winCyl F Y (genRed d x) := by
  rw [genCyl_eq, genRed_push (F.mul X Y).hom_isIso.strictMono, genRed_tensor, genRed_top, winCyl]

lemma lamp_cyl (hd : 0 ≤ d) (Y : N) (x : Sb (gen C (F X))) :
    lamp (genCyl F Y x) d = latCyl F Y (lamp x d) := by
  rw [lamp, genRed_cyl, bl_winCyl _ hd, lamp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
