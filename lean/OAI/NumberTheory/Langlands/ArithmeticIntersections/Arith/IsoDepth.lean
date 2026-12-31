module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps

/-!
# Depth under arithmetic isomorphism of the displays
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith} {m n : TMap R S}

public theorem TMap.Iso.bundle_square_depth (i : m.Iso n) (X : R.Bundle) :
    (m.bundle X).map (n.bundle X) (i.c.app X.obj).hom = (i.g.app X.gen).hom := by
  rw [Bundle.map]
  have nat : m.g.map X.iso.hom ≫ₐ (i.g.app X.gen).hom =
      (i.g.app _).hom ≫ₐ n.g.map X.iso.hom := i.g.natural _
  change (m.bundle X).iso.inv ≫ₐ
      S.η.map (i.c.app X.obj).hom ≫ₐ (n.fiber.app X.obj).hom ≫ₐ n.g.map X.iso.hom = _
  rw [← Mor.seq_assoc (S.η.map _),i.fiber,Mor.seq_assoc,← nat,
    ← Mor.seq_assoc (m.fiber.app _).hom]
  change (m.bundle X).iso.inv ≫ₐ (m.bundle X).iso.hom ≫ₐ _ = _
  simp

namespace Place.Eval

variable [S.Spot] {p : S.Place} (e : p.Eval)

lemma nonneg_g (i : m.Iso n) (X : R.Bundle) :
    0 ≤ e.depth (m.bundle X) (n.bundle X) (i.g.app X.gen).hom :=
  e.spot.strict_iff.mp (e.spot.strict_integral ⟨_,i.bundle_square_depth X⟩)

lemma depth_le_g (i : m.Iso n) (X Y : R.Bundle) (f : Mor X.gen Y.gen) :
    e.depth (m.bundle X) (m.bundle Y) (m.g.map f) ≤
      e.depth (n.bundle X) (n.bundle Y) (n.g.map f) := by
  have nat : m.g.map f ≫ₐ (i.g.app Y.gen).hom =
      (i.g.app _).hom ≫ₐ n.g.map f := i.g.natural _
  have h := (le_add_of_nonneg_right (e.nonneg_g i Y)).trans
    (e.spot.depth_seq (m.bundle X) _ _ (m.g.map f) _)
  have k : 0 ≤ e.depth (n.bundle X) (m.bundle X) (i.g.app X.gen).inv :=
    e.nonneg_g i.symm X
  have w := (h.trans (le_add_of_nonneg_left k)).trans (e.spot.depth_seq _ _ _ _ _)
  rwa [nat, ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq] at w

public theorem depth_iso_g (i : m.Iso n) (X Y : R.Bundle) (f : Mor X.gen Y.gen) :
    e.depth (m.bundle X) (m.bundle Y) (m.g.map f) =
      e.depth (n.bundle X) (n.bundle Y) (n.g.map f) :=
  le_antisymm (e.depth_le_g i _ _ _) (e.depth_le_g i.symm _ _ _)

end Place.Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
