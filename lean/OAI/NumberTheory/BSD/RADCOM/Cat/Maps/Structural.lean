module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Structural.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Transport of structural arrows for biproducts and distributivity
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Arr Ob
variable {C D : Sheet} {F : C.Map D} {X Y Z : C.Ob}

namespace Link

theorem arr_plusSwap (l m : F.Link) :
    (l ⊞ m).arr (m ⊞ l) (l.src.plusSwap m.src) = l.tgt.plusSwap m.tgt := by
  rwₒ [plusSwap, arr_pair, arr_snd, arr_fst, plusSwap]

theorem arr_plusAssoc (l m n : F.Link) :
    ((l ⊞ m) ⊞ n).arr (l ⊞ (m ⊞ n)) (l.src.plusAssoc m.src n.src) =
      l.tgt.plusAssoc m.tgt n.tgt := by
  rwₒ [plusAssoc, arr_pair, arr_pair,
    arr_comp _ (l ⊞ m), arr_comp _ (l ⊞ m),
    arr_fst, arr_fst_of, arr_snd, arr_snd_of, tgt_plus, plusAssoc]

theorem arr_plusSwap_of (l m : F.Link) (x : X = l.src) (y : Y = m.src) :
    (l ⊞ m).arr (m ⊞ l) (X.plusSwap Y) = l.tgt.plusSwap m.tgt := by
  rw [x, y, arr_plusSwap]

theorem arr_plusAssoc_of (l m n : F.Link) (x : X = l.src) (y : Y = m.src) (z : Z = n.src) :
    ((l ⊞ m) ⊞ n).arr (l ⊞ (m ⊞ n)) (X.plusAssoc Y Z) =
      l.tgt.plusAssoc m.tgt n.tgt := by
  rw [x, y, z, arr_plusAssoc]

variable [C.Tensor] [D.Tensor] [F.Sym]

theorem arr_plusMul (l m n : F.Link) :
    ((l ⊞ m) * n).arr (l * n ⊞ m * n) (l.src.plusMul m.src n.src) =
      l.tgt.plusMul m.tgt n.tgt := by
  rwₒ [plusMul, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, plusMul]

theorem arr_plusMul_of (l m n : F.Link) (x : X = l.src) (y : Y = m.src) (z : Z = n.src) :
    ((l ⊞ m) * n).arr (l * n ⊞ m * n) (X.plusMul Y Z) =
      l.tgt.plusMul m.tgt n.tgt := by
  rw [x, y, z, arr_plusMul]

theorem arr_mulPlus (l m n : F.Link) :
    (l * (m ⊞ n)).arr (l * m ⊞ l * n) (l.src.mulPlus m.src n.src) =
      l.tgt.mulPlus m.tgt n.tgt := by
  rwₒ [mulPlus, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, mulPlus]

theorem arr_mulPlus_of (l m n : F.Link) (x : X = l.src) (y : Y = m.src) (z : Z = n.src) :
    (l * (m ⊞ n)).arr (l * m ⊞ l * n) (X.mulPlus Y Z) =
      l.tgt.mulPlus m.tgt n.tgt := by
  rw [x, y, z, arr_mulPlus]

end Link

variable (F) [F.StrictAdd]

theorem arr_plusSwap (d : F.Dom X) (e : F.Dom Y) :
    F.arr (X.plusSwap Y) = (F.ob X).plusSwap (F.ob Y) := by
  rwₒ [plusSwap, arr_pair, arr_snd, arr_fst, plusSwap]

theorem arr_plusAssoc (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.plusAssoc Y Z) = (F.ob X).plusAssoc (F.ob Y) (F.ob Z) := by
  rwₒ [plusAssoc, arr_pair, arr_pair, arr_comp, arr_comp, arr_fst, arr_fst,
    arr_snd, arr_snd, ob_plus, plusAssoc]

variable [C.Tensor] [D.Tensor] [F.Sym] [F.StrictMul]

theorem arr_plusMul (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.plusMul Y Z) = (F.ob X).plusMul (F.ob Y) (F.ob Z) := by
  rwₒ [plusMul, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, plusMul]

theorem arr_mulPlus (d : F.Dom X) (e : F.Dom Y) (k : F.Dom Z) :
    F.arr (X.mulPlus Y Z) = (F.ob X).mulPlus (F.ob Y) (F.ob Z) := by
  rwₒ [mulPlus, arr_pair, arr_mul, arr_mul, arr_fst, arr_snd, arr_id, mulPlus]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
