module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Nat
public import OAI.NumberTheory.Langlands.TFun.Test
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFExact

/-! Monoidality of square propagated from generic side. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

private theorem detect_eq {X Y : S.C} [IsBundle Y] {f g : Mor X Y}
    (h : S.η.map f = S.η.map g) : f = g :=
  sub_eq_zero.mp (IsBundle.detect (by rw [AF.map_sub, h, sub_self]))

theorem TMap.respects_of_square (m n : TMap R S) {c : AT m.c n.c} {g : AT m.g n.g}
    (h : m.Square n.toAddMap c g) (hg : m.gT.Respects n.gT g) :
    m.cT.Respects n.cT c := by
  have hk : (m.cT.seq S.ηT).Respects (n.cT.seq S.ηT) (c.post S.η) := by
    let k := (m.fiberTI.hom.seq (hg.tt.pre R.ηT)).seq n.fiberTI.symm.hom
    have e : k.toAT = c.post S.η := by
      ext X
      change ((m.fiber.app X).hom ≫ₐ g.app _) ≫ₐ (n.fiber.app X).inv = S.η.map (c.app X)
      rw [← h, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
    rw [← e]
    exact TFun.respects k
  constructor
  · intro X Y
    obtain ⟨A, p, hA, hp⟩ := R.cover' X
    obtain ⟨B, q, hB, hq⟩ := R.cover' Y
    let : IsBundle A := ⟨hA⟩
    let : IsBundle B := ⟨hB⟩
    have he : (p ⊗ₐ q).Epic := by
      rw [← wr_seq_wl]
      exact ((R.rightExact_right _).map_epic hp).seq ((R.rightExact_left _).map_epic hq)
    apply TFun.MulTest.of_epic p q (m.exactC.map_epic he)
    exact detect_eq (Y := n.c (A ⊗ₒ B)) (hk.post_mul S.ηT A B)
  · exact detect_eq (Y := n.c (tUnit R.C)) (hk.post_unit S.ηT)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
