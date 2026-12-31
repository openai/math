module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.PeelSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceSeq
import OAI.NumberTheory.Langlands.AcReassociation

/-! Composition of pairing data -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Pairing

open scoped Ac

variable {R S T : Arith} {W : Ac} [Tensor W]
    {F : TFun W R.B} {G : TFun W S.B} {H : TFun W T.B}
    {m n k : AddMap R S} {m' n' k' : AddMap S T}
    {M : m.Mover F G} {K : k.Mover F G}
    {M' : m'.Mover G H} {K' : k'.Mover G H}
    (p : Pairing M n K) (q : Pairing M' n' K')

def seq : Pairing (M.seq M') (n.seq n') (K.seq K') where
  split X Y := (k'.g.iso (p.split X Y)).trans (q.split _ _)
  nat f Y := by
    simp only [seq_g, IsoA.trans_hom, AF.iso_hom, AF.seq_obj, AF.seq_map]
    rw [← raₐ% k'.g.map_seq, p.nat, raₐ% k'.g.map_seq, q.nat, Mor.seq_assoc]
  form A B := by
    rw [Form.reframe_trans, seq_form, ← k'.form_reframe, p.form, q.form, seq_form, seq_form]
  left := p.left.seq q.left
  total := p.total.seq q.total
  swap X Y P := by
    simp only [Mover.Peel.seq, seq_g, IsoA.trans_hom, AF.iso_hom, AF.seq_obj, AF.seq_map,
      wr_seq, Mor.seq_assoc]
    rw [← raₐ% q.total.nat, q.swap]
    rw [← raₐ% k'.g.map_seq (p.total.map _ _), ← raₐ% k'.g.map_seq,
      Mor.seq_assoc (p.total.map _ _), p.swap]
    rw [raₐ% k'.g.map_seq, raₐ% k'.g.map_seq, raₐ% q.nat]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Pairing
