module

public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Substituting a central element of known kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


open scoped Ac

variable {C : Ac} [Abel C] {X Y : C}
    {p d : Mor X X} {q : Mor X Y}

lemma Ac.CuffPair.ker (h : CuffPair p q d) :
    d.ker = q.ker :=
  h.pd.range.symm.trans h.pq.range

lemma Ac.CuffPair.fin [Measured C] (h : CuffPair p q d)
    (a : AT (AF.id C) (AF.id C)) (k : ((a.app X) : Mor X X).ker = q.ker) :
    CuffPair p q (a.app X) := by
  have u : ExactA p (a.app X) := ExactA.iff_range.mpr (h.pq.range.trans k.symm)
  refine ⟨u, (len_faithful C).exact_of_rk_add ?_ ((add_comm _ _).trans ((len C).rk_add u)),
    h.pq, h.epic⟩
  exact (a.natural p).symm.trans u.seq_eq_zero

end OAI.NumberTheory.Langlands
