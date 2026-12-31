module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Tensoring by a bundle as an additive map
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A : R.Bundle)

@[instance_reducible]
def tensorRight : AddMap R R where
  c := tRight A.obj
  g := tRight A.gen
  fiber := {
    app X := (R.ηT.mul X _).symm.trans ((IsoA.refl _).tensor A.iso)
    natural := by
      intro X Y f
      change R.ηT.map (f ⊗ₐ aid _) ≫ₐ (R.ηT.mul _ _).inv ≫ₐ aid _ ⊗ₐ A.iso.hom =
        ((R.ηT.mul _ _).inv ≫ₐ aid _ ⊗ₐ A.iso.hom) ≫ₐ R.ηT.map f ⊗ₐ aid _
      rw [← Mor.seq_assoc, R.ηT.mul_inv_nat]
      simp [tMap_seq_tMap]
  }
  exactC := by
    exact (R.exact_left' _ A.isBundle.detectInto).of_iso ⟨tBraid _, fun _ => tBraid_nat ..⟩
  exactG := by
    exact (R.exact_leftG _).of_iso ⟨tBraid _, fun _ => tBraid_nat ..⟩
  isBundle := fun {X} [_] => inferInstanceAs (IsBundle (X ⊗ₒ A.obj))

theorem tensorRight_bundle (B : R.Bundle) :
    A.tensorRight.bundle B = B.tensor A := by
  suffices h : (A.tensorRight.bundle B).iso = (B.tensor A).iso by
    exact congrArg (fun i => Bundle.mk _ _ i (B.tensor A).isBundle) h
  apply IsoA.ext
  change ((R.ηT.mul _ _).inv ≫ₐ aid _ ⊗ₐ A.iso.hom) ≫ₐ B.iso.hom ⊗ₐ aid _ =
    (R.ηT.mul _ _).inv ≫ₐ B.iso.hom ⊗ₐ A.iso.hom
  simp [tMap_seq_tMap]

@[instance_reducible]
def tensorLeft : AddMap R R where
  c := tLeft A.obj
  g := tLeft A.gen
  fiber := {
    app X := (R.ηT.mul _ X).symm.trans (A.iso.tensor (IsoA.refl _))
    natural := by
      intro X Y f
      change R.ηT.map (aid _ ⊗ₐ f) ≫ₐ (R.ηT.mul _ _).inv ≫ₐ A.iso.hom ⊗ₐ aid _ =
        ((R.ηT.mul _ _).inv ≫ₐ A.iso.hom ⊗ₐ aid _) ≫ₐ aid _ ⊗ₐ R.ηT.map f
      rw [← Mor.seq_assoc, R.ηT.mul_inv_nat]
      simp [tMap_seq_tMap]
  }
  exactC := R.exact_left' _ A.isBundle.detectInto
  exactG := R.exact_leftG _
  isBundle := fun {X} [_] => inferInstanceAs (IsBundle (A.obj ⊗ₒ X))

theorem tensorLeft_bundle (B : R.Bundle) :
    A.tensorLeft.bundle B = A.tensor B := by
  suffices h : (A.tensorLeft.bundle B).iso = (A.tensor B).iso by
    exact congrArg (fun i => Bundle.mk _ _ i (A.tensor B).isBundle) h
  apply IsoA.ext
  change ((R.ηT.mul _ _).inv ≫ₐ A.iso.hom ⊗ₐ aid _) ≫ₐ aid _ ⊗ₐ B.iso.hom =
    (R.ηT.mul _ _).inv ≫ₐ A.iso.hom ⊗ₐ B.iso.hom
  simp [tMap_seq_tMap]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
