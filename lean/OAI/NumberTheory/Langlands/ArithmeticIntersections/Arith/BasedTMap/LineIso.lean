module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IntIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineSend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
import OAI.NumberTheory.Langlands.DenseTI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle

/-! Isomorphism test on wires and line values -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap

open scoped Ac

variable {ι : Type} {C : Ac.{0}} [Tensor C] {R S : Arith}
    {F : TFun C R.B} {G : TFun C S.B} {l : ι → R.UnitForm}
    [SquareAPI] (m n : BasedTMap F G) (hF : F.ExprGenerates l)

include hF

private theorem int_expr
    (hl : ∀ i, m.unitForm (l i) = n.unitForm (l i))
    (g : TI m.gT n.gT)
    (hg : ∀ X, g.app (F.bundle X).gen = (m.giso X).trans (n.giso X).symm)
    (Y : R.G) (L : Form Y) :
    m.IntOn n.toAddMap g.toAI.hom Y L := by
  obtain ⟨X, p, hp⟩ := hF.forms L
  let U := p.eval F.toAF l
  have he : m.sendForm U = n.sendForm U :=
    (m.sendForm_line hl p).trans (n.sendForm_line (fun _ => rfl) p).symm
  have he' : (m.form U).reframe (g.app (F.bundle X).gen) = n.form U := by
    unfold BasedAddMap.sendForm at he
    rw [hg, Form.reframe_trans, he, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl]
  exact SquareAPI.interval ((Form.reframe_eq_iff ..).mp he').1 hp

public theorem iso_of_expr (hc : ∀ ⦃X⦄ (p : (F.bundle X).Cut), m.cut p = n.cut p)
    (hl : ∀ i, m.unitForm (l i) = n.unitForm (l i)) : Nonempty (m.Iso n) := by
  obtain ⟨g,hg⟩ := AF.SubquotDense.exists_ti (m := F.seq R.genT)
    hF.generic (F := m.gT) (G := n.gT) m.exactG n.exactG
    (m.gTI.trans n.gTI.symm) (by
      intro X p
      change ((m.giso X).hom ≫ₐ (n.giso X).inv).push _ = _
      have h := hc p
      unfold BasedAddMap.cut at h
      erw [Mor.seq_push, h, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
      rfl)
  change ∀ X, g.app (F.bundle X).gen = (m.giso X).trans (n.giso X).symm at hg
  obtain ⟨i, rfl⟩ := iso_of_int_on _ _ g (m.int_expr n hF hl g hg)
    (n.int_expr m hF (fun j => (hl j).symm) g.symm
      (fun X => congrArg IsoA.symm (hg X)))
  have h : m.Square n.toAddMap i.c.toAI.hom i.g.toAI.hom := i.fiber
  refine ⟨⟨i, fun X => ?_⟩⟩
  apply (m.bundle (F.bundle X)).map_injective (G.bundle X)
  rw [Bundle.map_seq _ (n.bundle (F.bundle X))]
  have k := h.bundle_map (F.bundle X)
  change (_ : _ → _) (i.c.app _).hom = (i.g.app _).hom at k
  rw [k, hg, IsoA.trans_hom]
  rw [Mor.seq_assoc, IsoA.symm_hom]
  change _ ≫ₐ (n.giso X).inv ≫ₐ (n.giso X).hom = (m.giso X).hom
  rw [IsoA.inv_hom, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap
