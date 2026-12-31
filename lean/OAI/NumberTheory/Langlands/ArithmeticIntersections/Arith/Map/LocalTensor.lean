module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

import OAI.NumberTheory.Langlands.TensorSbBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.LocalBounded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
public import OAI.NumberTheory.Langlands.LocalExactTensor

/-!
# Extension on local tensors

Under `SlopeTensor` the local passage preserves tensor operations.
Extension of bounded arrows is tensor with the constraints coming from
arithmetic bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
open scoped Ac
variable {R S : Arith} (m : Map R S)
variable {v : Place R} {w : Place S} (h : m.place v = w)

include h in
theorem reduceHom_tailMul (d : ℝ) (X Y : R.C) :
    ((m.tc.mul _ _).hom ≫ₐ m.c.map (v.tailMul d X Y).hom) ≫ₐ
        m.reduceHom v w (-d) 0 (X ⊗ₒ Y) =
      m.reduceHom v w (-d) 0 X ⊗ₐ m.reduceHom v w (-d) 0 Y ≫ₐ
        (w.tailMul d _ _).hom ≫ₐ (w.tail d).map (m.tc.mul X Y).hom := by
  apply ((m.exactC.map_epic (v.cutTail_epic d X)).tensor
    (m.exactC.map_epic (v.cutTail_epic d Y))).cancel.mp
  rw [Mor.seq_assoc, raₐ% (m.tc.mul_nat _ _), ← raₐ% (m.c.map_seq _ _),
    v.cut_tailMul,m.c_cutTail h, raₐ% tMap_seq_tMap,m.c_cutTail h,m.c_cutTail h,
    raₐ% (w.cut_tailMul d _ _), ← w.cutTail_nat]

variable [v.Central] [w.Central] [SlopeTensor R] [SlopeTensor S]

theorem localTensor : (m.onTors h).LocalTensor where
  toLocalExact := m.localExact h
  unital := ⟨(w.formalF.iso m.bundleT.unit).trans (m.formalIso h _).symm⟩

theorem formalIso_mul (A B : R.B) :
    (((m.localTensor h).fbT.mul (v.formalF A) (v.formalF B)).hom ≫ₐ
        (m.localExact h).fb.map (v.formalT.mul A B).hom) ≫ₐ (m.formalIso h (A ⊗ₒ B)).hom =
      (m.formalIso h A).hom ⊗ₐ (m.formalIso h B).hom ≫ₐ
        (w.formalT.mul (m.bundleAF A) (m.bundleAF B)).hom ≫ₐ
        w.formalF.map (m.bundleT.mul A B).hom := by
  apply FB.ext
  intro d
  apply w.torsSub.incl_faithful
  simp only [AF.map_seq, (m.localTensor h).win_mul]
  erw [m.onTors_mul h]
  exact m.reduceHom_tailMul h d (R.obj A) (R.obj B)

def formalTI :
    TI (v.formalT.seq (m.localTensor h).fbT) (m.bundleT.seq w.formalT) :=
  TI.ofMul (m.formalAI h) (m.formalIso_mul h)

private theorem bd_mul {R : Arith} [SlopeTensor R] (v : Place R) [v.Central] (A B : R.B) :
    (v.formalBdT.mul A B).hom = (bd _).map (v.formalT.mul A B).hom :=
  Mor.aid_seq ((bd _).map (v.formalT.mul A B).hom)

set_option backward.isDefEq.respectTransparency.types false in
open BF in
def formalBdTI :
    TI (v.formalBdT.seq (m.localTensor h).bfT) (m.bundleT.seq w.formalBdT) :=
  TI.ofMul (m.formalBdAI h) (by
    intro A B
    change (((m.localTensor h).bfT.mul ((bd _) (v.formalF A)) ((bd _) (v.formalF B))).hom ≫ₐ
        (m.localExact h).bmap (v.formalBdT.mul A B).hom) ≫ₐ
        (bd _).map (m.formalIso h (A ⊗ₒ B)).hom =
      (bd _).map (m.formalIso h A).hom ⊗ₐ (bd _).map (m.formalIso h B).hom ≫ₐ
        (w.formalBdT.mul (m.bundleT A) (m.bundleT B)).hom ≫ₐ
        (bd _).map (w.formalF.map (m.bundleT.mul A B).hom)
    have e := congrArg (bd _).map (m.formalIso_mul h A B)
    simp only [AF.map_seq,bd_tensor] at e
    rw [bd_mul v, bd_mul w, STFun.LocalTensor.bfT_mul,AF.LocalExact.bmap_bd]
    exact e)

@[instance_reducible] def onLT : TFun v.L w.L :=
  { (m.formalBdTI h).imageT with toAF := m.onL h }

def boundedTI :
    TI (v.boundedT.seq (m.localTensor h).bfT) ((m.onLT h).seq w.boundedT) :=
  (m.formalBdTI h).imageTI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
