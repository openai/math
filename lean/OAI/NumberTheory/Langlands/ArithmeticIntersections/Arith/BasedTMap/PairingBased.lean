module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Pairing
import OAI.NumberTheory.Langlands.STFun.PairSwap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! Canonical pairing for a based tensor map -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap

open CategoryTheory.Langlands

open scoped Ac

variable {R S : Arith} {W : Ac} [Tensor W]
    {F : TFun W R.B} {G : TFun W S.B} (m : BasedTMap F G)

def peel : m.mover.Peel where
  map X P := (m.tg.mul X _).inv ≫ₐ m.g X ◁ₐ (m.giso P).hom
  nat f P := by
    erw [← Mor.seq_assoc, m.gT.mul_inv_nat f (aid _)]
    erw [m.g.map_aid, Mor.seq_assoc, Mor.seq_assoc, tMap_seq_tMap, tMap_seq_tMap]
    erw [Mor.aid_seq, Mor.seq_aid, Mor.aid_seq, Mor.seq_aid]
    rfl
  gen A P := by
    simp only [AddMap.Mover.gen, mover]
    erw [Bundle.map_seq _ ((m.bundle A).tensor (m.bundle (F.bundle P))),
      Bundle.map_tensor, Bundle.map_aid, m.mul_inv]
    rfl

private theorem swapAux {C D : Ac} [Tensor C] [Tensor D]
    (T : STFun C D) (X Y Z : C) {V : D} (i : Mor (T Z) V) :
    ((T.mul (X ⊗ₒ Y) Z).inv ≫ₐ _ ◁ₐ i) ≫ₐ
      (T.mul X Y).inv ▷ₐ V ≫ₐ (tSwapRight ..).hom =
      T.map (tSwapRight ..).hom ≫ₐ (T.mul _ Y).inv ≫ₐ
        ((T.mul X Z).inv ≫ₐ _ ◁ₐ i) ▷ₐ T Y := by
  rw [Mor.seq_assoc, ← Mor.seq_assoc (_ ◁ₐ i), tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]
  have hs : (T.mul X Y).inv ⊗ₐ i ≫ₐ (tSwapRight ..).hom =
      (T.mul X Y).inv ▷ₐ T Z ≫ₐ (tSwapRight ..).hom ≫ₐ (T X ◁ₐ i) ▷ₐ T Y := by
    rw [← tSwapRight_nat (aid (T X)) (aid (T Y)) i, tMap_aid, ← Mor.seq_assoc,
      tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]
  rw [hs, ← Mor.seq_assoc (_ ▷ₐ T Z), ← Mor.seq_assoc,
    T.mul_inv_tSwapRight, wr_seq]
  simp only [Mor.seq_assoc]

def pairing : AddMap.Pairing m.mover m.toAddMap m.mover where
  split X Y := (m.tg.mul X Y).symm
  nat f Y := by simpa using! m.gT.mul_inv_nat f (aid Y)
  form A B := by
    erw [m.form_tensor, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]
  left := m.peel
  total := m.peel
  swap X Y P := by exact swapAux m.gT.toSTFun X Y _ (m.giso P).hom

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap
