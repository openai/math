module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Isogeny.IsogenyBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic

/-!
# Transport isogenies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace AddMap

variable {R S : Arith} (J : AddMap R S) (u : R.Isogeny)

theorem fiber_eq' (A B : R.Bundle) (f : Mor A.obj B.obj) :
    (J.bundle A).map (J.bundle B) (J.c.map f) = J.g.map (A.map B f) := by
  rw [Bundle.map_eq_iff]
  change _ ≫ₐ (J.fiber.app B.obj).hom ≫ₐ J.g.map _ =
    ((J.fiber.app A.obj).hom ≫ₐ J.g.map _) ≫ₐ _
  rw [Mor.seq_assoc _ (J.g.map _), ← J.g.map_seq, Bundle.iso_seq_map, J.g.map_seq]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc]
  exact congrArg (· ≫ₐ J.g.map _) (J.fiber.natural f)

@[implicit_reducible] def isogeny : S.Isogeny where
  src := J.bundle u.src
  tgt := J.bundle u.tgt
  f := J.c.map u.f
  iso := by rw [fiber_eq']; exact J.g.map_isIso u.iso

@[simp] theorem isogeny_src : (J.isogeny u).src = J.bundle u.src := rfl
@[simp] theorem isogeny_tgt : (J.isogeny u).tgt = J.bundle u.tgt := rfl
theorem isogeny_f : (J.isogeny u).f = J.c.map u.f := rfl
theorem isogeny_hom : (J.isogeny u).hom = J.g.map u.hom := fiber_eq' ..
theorem isogeny_inv : (J.isogeny u).inv = J.g.map u.inv := Isogeny.inv_eq _ (by
  rw [isogeny_hom, ← J.g.map_seq, u.hom_inv, J.g.map_aid]
  rfl)

end AddMap

variable {R S : Arith}

theorem Isogeny.Compare.map {u v : R.Isogeny} (h : u.Compare v) (J : TMap R S) :
    (J.isogeny u).Compare (J.isogeny v) := by
  obtain ⟨a, ha⟩ := h
  let k := (J.tc.mul u.tgt.obj v.src.obj).hom ≫ₐ J.c.map a ≫ₐ
    (J.tc.mul u.src.obj v.tgt.obj).inv
  refine ⟨k, ?_⟩
  change k ≫ₐ (J.c.map u.f ▷ₐ J.c v.tgt.obj) = J.c u.tgt.obj ◁ₐ J.c.map v.f
  apply (J.tc.mul u.tgt.obj v.tgt.obj).hom_isIso.cancel_right.mp
  rw [← J.c.map_aid, ← J.c.map_aid, Mor.seq_assoc, J.tc.mul_nat, J.tc.mul_nat]
  unfold k
  rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom_seq, ← J.c.map_seq, ha]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
