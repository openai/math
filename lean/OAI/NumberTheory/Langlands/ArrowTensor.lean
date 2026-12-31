module

public import OAI.NumberTheory.Langlands.ResolutionArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Tensor compatibility for arrows -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {R S : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith}
variable {X X' Y Y' : C}

namespace TFun

variable (F : TFun C R.B)

def genMul (X Y : C) :
    IsoA ((F.bundle X).gen ⊗ₒ (F.bundle Y).gen) (F.bundle (X ⊗ₒ Y)).gen :=
  R.gen.iso (F.mul X Y)

def genTensor (f : Mor (F.bundle X).gen (F.bundle X').gen)
    (g : Mor (F.bundle Y).gen (F.bundle Y').gen) :
    Mor (F.bundle (X ⊗ₒ Y)).gen (F.bundle (X' ⊗ₒ Y')).gen :=
  (F.genMul X Y).inv ≫ₐ f ⊗ₐ g ≫ₐ (F.genMul X' Y').hom

theorem genMul_eq (X Y : C) : F.genMul X Y = (F.seq R.genT).mul X Y := by
  apply IsoA.ext
  exact (Mor.aid_seq _).symm

end TFun

namespace ArithmeticIntersections.Arith.BasedTMap

variable {F : TFun C R.B} {G : TFun C S.B} (m : BasedTMap F G)

theorem giso_mul (X Y : C) :
    (m.gT.mul _ _).hom ≫ₐ m.g.map (F.genMul X Y).hom ≫ₐ (m.giso _).hom =
      (m.giso X).hom ⊗ₐ (m.giso Y).hom ≫ₐ (G.genMul _ _).hom := by
  rw [← Mor.seq_assoc, TFun.genMul_eq, TFun.genMul_eq]
  exact m.gTI.mul X Y

theorem giso_arrow (f : Mor (F.bundle X).gen (F.bundle X').gen) :
    (m.giso X).hom ≫ₐ m.arrow f = m.g.map f ≫ₐ (m.giso X').hom := by
  rw [BasedAddMap.arrow, IsoA.hom_inv_seq]

theorem arrow_tensor (f : Mor (F.bundle X).gen (F.bundle X').gen)
    (g : Mor (F.bundle Y).gen (F.bundle Y').gen) :
    m.arrow (F.genTensor f g) = G.genTensor (m.arrow f) (m.arrow g) := by
  unfold TFun.genTensor
  apply (G.genMul X Y).hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq]
  apply ((m.giso X).tensor (m.giso Y)).hom_isIso.cancel_left.mp
  rw [IsoA.tensor_hom]
  rw [← Mor.seq_assoc, ← giso_mul]
  simp only [Mor.seq_assoc, giso_arrow]
  rw [← raₐ% AF.map_seq, IsoA.hom_inv_seq, AF.map_seq]
  erw [Mor.seq_assoc, ← raₐ% m.gT.mul_nat, giso_mul]
  rw [raₐ% tMap_seq_tMap, raₐ% tMap_seq_tMap, giso_arrow, giso_arrow]
  rfl
