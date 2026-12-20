module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Word
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SlotRank
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# The cylinder ring as a direct limit
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

private def push (v w : Word C) (h : v ≤ w) : v.ob.End →+* w.ob.End :=
  (Word.embed h).op

private instance : DirectedSystem (fun v : Word C => v.ob.End) (push · · ·) where
  map_self := by intro v x; rw [push, Word.embed_refl]; exact Hom.ext (Slot.arr_ofEq_op ..)
  map_map := by intro _ _ _ h k x; unfold push; rw [Word.embed_trans h k, Slot.comp_op]

public section

/-- Ring of local operators. -/
def Cyl (C : Sheet) [C.Tensor] [C.Length] [C.Rectangle] : Type 1 :=
  DirectLimit (fun v : Word C => v.ob.End) push

@[no_expose] instance : Ring (Cyl C) := by unfold Cyl; infer_instance

namespace Word
variable {v w : Word C}

def cyl (v : Word C) : v.ob.End →+* Cyl C :=
  DirectLimit.Ring.of _ push v

lemma cyl_embed (h : v ≤ w) (x) : w.cyl ((embed h).op x) = v.cyl x :=
  DirectLimit.Ring.of_f (f := push) h x

lemma cyl_injective [C.ProductLength] [C.Ranked] (v : Word C) :
    Function.Injective v.cyl :=
  DirectLimit.mk_injective push (fun _ w h => (embed h).inj w.pos) v

end Word

namespace Cyl

lemma exists₁ (x : Cyl C) : ∃ v : Word C, ∃ f, x = v.cyl f :=
  DirectLimit.exists_eq_mk push x

lemma exists₂ (x y : Cyl C) : ∃ v : Word C, ∃ f g, x = v.cyl f ∧ y = v.cyl g :=
  DirectLimit.exists_eq_mk₂ push x y

lemma exists₃ (x y z : Cyl C) :
    ∃ v : Word C, ∃ f g h, x = v.cyl f ∧ y = v.cyl g ∧ z = v.cyl h :=
  DirectLimit.exists_eq_mk₃ push x y z

def shift (σ : Equiv.Perm ℕ) : Cyl C →+* Cyl C :=
  DirectLimit.Ring.lift _ push _ (fun v => (v.move σ).cyl) fun v w h x => by
    have t := Word.cyl_embed (Word.move_le σ h) x
    rw [Word.embed_move] at t
    exact t

lemma shift_cyl (σ) (v : Word C) (x) : shift σ (v.cyl x) = (v.move σ).cyl x := by rfl

variable [C.ProductLength]

def density : Cyl C → ℝ :=
  DirectLimit.lift push (fun v f => len f.arr / v.ob.rk) fun v w h f => by
    rw [push, Slot.len_op]
    rw [← mul_div_assoc, ← div_mul_eq_mul_div, mul_div_cancel_right₀ _ w.pos.ne']

lemma density_cyl (v : Word C) (x) :
    density (v.cyl x) = len x.arr / v.ob.rk := by rfl

end Cyl
end
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
