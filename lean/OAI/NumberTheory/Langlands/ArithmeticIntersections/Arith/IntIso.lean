module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareTensor

/-! Isomorphism from integrality (both directions) -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
variable [SquareAPI] {R S : Arith}

private theorem square_inverse {m n : AddMap R S}
    (g : AI m.g n.g) {c d}
    (h : m.Square n c g.hom)
    (h' : n.Square m d g.symm.hom)
    (X) : c.app X ≫ₐ d.app X = aid _ := by
  have he : g.hom.seq g.symm.hom = AT.id _ := AT.ext fun X => (g.app X).hom_inv
  have hh : c.seq d = AT.id _ :=
    SquareAPI.unique (h.seq h') (by rw [he]; exact .id _)
  exact congrArg (·.app X) hh

public theorem iso_of_int_on (m n : TMap R S) (g : TI m.gT n.gT)
    (h : ∀ X L, m.IntOn n.toAddMap g.toAI.hom X L)
    (h' : ∀ X L, n.IntOn m.toAddMap g.symm.toAI.hom X L) :
    ∃ e : TMap.Iso m n, e.g = g := by
  obtain ⟨c, hc⟩ := SquareAPI.lift _ _ _ h
  obtain ⟨d, hd⟩ := SquareAPI.lift _ _ _ h'
  let j : AI m.c n.c :=
    ⟨fun X => ⟨_, _, square_inverse _ hc hd X, square_inverse _ hd hc X⟩, c.natural⟩
  have hj : m.cT.Respects n.cT j.hom :=
    m.respects_of_square n hc (TFun.respects g.hom)
  exact ⟨⟨hj.ti, g, hc⟩, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
