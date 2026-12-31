module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plays
import OAI.NumberTheory.Langlands.LocalFlare
import OAI.NumberTheory.Langlands.BL.BLInterval

/-!
# Edge clipping

Pick off either end of a long lattice window.
Addition formulas for ranks will be used to control the error
at short lengths from relative errors at long ones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C]
    {A : FB C} {a b : ℝ}

def head (L : BL A) (a : ℝ) := L ⊔ (BL.base A).move (-a)
def rear (L : BL A) (a : ℝ) := BL.base A ⊓ L.move a

lemma head_mono : Monotone fun L : BL A => head L a :=
  fun _ _ h => sup_le_sup_right h _

lemma rear_mono : Monotone fun L : BL A => rear L a :=
  fun _ _ h => inf_le_inf_left _ (BL.move_le_move.mpr h)

lemma head_ofSb (ha : 0 ≤ a) (h : a ≤ b) (W : Sb (win b A)) :
    head (BL.ofSb W) a = BL.ofSb ((down _ h).push W) :=
  (BL.ofSb_push_down ha h W).symm

lemma rear_ofSb (h : a ≤ b) (W : Sb (win b A)) :
    rear (BL.ofSb W) (b-a) = BL.ofSb ((up _ h).pull W) := by
  conv_rhs => rw [← BL.ofSb_pull_down h, ← Mor.seq_pull, down_up, ← FB.win_tau, BL.ofSb_pull]
  ext x
  rw [rear,BL.mem_inf,BL.mem_move,BF.mem_pull,BF.run_bd,Tube.map_tau (sub_nonneg.mpr h)]

variable [Measured C]

lemma rk_edges (L : BL A) (a : ℝ) : rk (head L a) + rk (rear L a) = rk L := by
  have e : rear L a = (L ⊓ (BL.base A).move (-a)).move a := by
    ext x
    simp [rear, BL.mem_move, Tube.move_move, and_comm]
  rw [head,e,Mixer.rank_move,← add_assoc,rk_sup_add_rk_inf,Mixer.rank_move,BL.rk_base]
  ring

variable [LengthComplete C] [GenericKit.{0}]

lemma head_lamp (x : Sb (gen C A)) (ha : 0 ≤ a) (h : a ≤ b) :
    head (lamp x b) a = lamp x a := by
  rw [lamp,head_ofSb ha h,genRed_down,lamp]

lemma rear_lamp (x : Sb (gen C A)) (h : a ≤ b) :
    rear (lamp x b) (b-a) = lamp x a := by
  rw [lamp,rear_ofSb h,genRed_up,lamp]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
