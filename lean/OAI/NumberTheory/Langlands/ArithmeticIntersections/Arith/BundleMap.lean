module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Bundle operations on maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

theorem AddMap.bundle_map (m : AddMap R S) (A B : R.Bundle) (f : Mor A.obj B.obj) :
    (m.bundle A).map (m.bundle B) (m.c.map f) = m.g.map (A.map B f) := by
  change (m.g.map A.iso.inv ≫ₐ _) ≫ₐ (m.c.seq S.η).map f ≫ₐ
    (m.fiber.app B.obj).hom ≫ₐ m.g.map B.iso.hom = m.g.map (_ ≫ₐ _ ≫ₐ _)
  rw [AF.map_seq, AF.map_seq, Mor.seq_assoc, ← Mor.seq_assoc ((m.c.seq _).map _),
    m.fiber.natural, Mor.seq_assoc, IsoA.inv_hom_seq]
  rfl

namespace AddMap

variable (m : AddMap R S)

theorem integral_bundle_map (A B : R.Bundle) {f : Mor A.gen B.gen}
    (h : A.Integral B f) : (m.bundle A).Integral (m.bundle B) (m.g.map f) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨_, m.bundle_map A B f⟩

end AddMap

namespace TMap

variable (m : TMap R S)

theorem unit_hom :
    S.unit.map (m.bundle R.unit) m.tc.unit.hom = m.tg.unit.hom := by
  rw [Bundle.map_eq_iff]
  change S.η.map _ ≫ₐ (m.fiber.app R.unit.obj).hom ≫ₐ m.g.map R.ηT.unit.inv =
    S.ηT.unit.inv ≫ₐ m.tg.unit.hom
  apply S.ηT.unit.hom_isIso.cancel_left.mp
  erw [IsoA.hom_inv_seq, ← Mor.seq_assoc (S.η.map _), ← Mor.seq_assoc, m.fiber_unit,
    Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid]

theorem mul_hom (A B : R.Bundle) :
    ((m.bundle A).tensor (m.bundle B)).map (m.bundle (A.tensor B))
      (m.tc.mul A.obj B.obj).hom = (m.tg.mul A.gen B.gen).hom := by
  rw [Bundle.map_eq_iff]
  apply (S.ηT.mul _ _).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc _ ((m.bundle A).tensor _).iso.hom, Bundle.mul_iso_tensor]
  change (S.ηT.mul (m.c A.obj) (m.c B.obj)).hom ≫ₐ _ ≫ₐ
      (m.fiber.app (A.obj ⊗ₒ B.obj)).hom ≫ₐ m.g.map (A.tensor B).iso.hom =
    ((m.fiber.app A.obj).hom ≫ₐ m.g.map A.iso.hom) ⊗ₐ
      ((m.fiber.app B.obj).hom ≫ₐ m.g.map B.iso.hom) ≫ₐ _
  erw [← Mor.seq_assoc (S.η.map _), ← Mor.seq_assoc, m.fiber_mul,
    Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, Bundle.mul_iso_tensor,
    tMap_seq, Mor.seq_assoc, m.tg.mul_nat]

theorem unit_inv :
    (m.bundle R.unit).map S.unit m.tc.unit.inv = m.tg.unit.inv :=
  congrArg IsoA.inv (show S.unit.mapIso (m.bundle R.unit) m.tc.unit = m.tg.unit
    from IsoA.ext m.unit_hom)

theorem mul_inv (A B : R.Bundle) :
    (m.bundle (A.tensor B)).map ((m.bundle A).tensor (m.bundle B))
      (m.tc.mul A.obj B.obj).inv = (m.tg.mul A.gen B.gen).inv :=
  congrArg IsoA.inv (show ((m.bundle A).tensor (m.bundle B)).mapIso
    (m.bundle (A.tensor B)) (m.tc.mul A.obj B.obj) = m.tg.mul A.gen B.gen
      from IsoA.ext (m.mul_hom A B))

end TMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
