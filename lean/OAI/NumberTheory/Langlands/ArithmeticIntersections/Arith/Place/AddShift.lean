module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.ATBasic

/-! # Shifting as an additive map -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) (a : ℝ)

/-- Shift by time `a`. -/
@[instance_reducible]
def addShift : AddMap R R where
  c := v.shift a
  g := AF.id _
  fiber :=
    (v.lineBundle a).tensorRight.fiber.trans
      ⟨fun _ => tRUnit _, fun _ => tRUnit_nat _⟩
  exactC := (v.lineBundle a).tensorRight.exactC
  exactG := fun _ _ _ _ _ h => h
  isBundle := (v.lineBundle a).tensorRight.isBundle

theorem addShift_bundle (A : R.Bundle) :
    (v.addShift a).bundle A = A.shift v a := by
  let L := v.lineBundle a
  suffices h : ((v.addShift a).bundle A).iso = (A.shift v a).iso by
    exact congrArg (fun i => Bundle.mk _ _ i (A.shift v a).isBundle) h
  apply IsoA.ext
  change (((R.ηT.mul _ _).inv ≫ₐ aid _ ⊗ₐ L.iso.hom) ≫ₐ (tRUnit _).hom) ≫ₐ A.iso.hom =
    ((R.ηT.mul _ _).inv ≫ₐ A.iso.hom ⊗ₐ L.iso.hom) ≫ₐ (tRUnit _).hom
  erw [Mor.seq_assoc, ← tRUnit_nat, Mor.seq_assoc, ← Mor.seq_assoc (aid _ ⊗ₐ L.iso.hom),
    tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
