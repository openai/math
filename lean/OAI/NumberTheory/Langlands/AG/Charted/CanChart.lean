module

public import OAI.NumberTheory.Langlands.AG.Charted.ChartNet
public import OAI.NumberTheory.Langlands.AG.GoodChart

/-! # Good nets on charted groupoids -/

public section

namespace OAI.NumberTheory.Langlands.AG
open Space

lemma Charted.goodNet {k : Type} [Field k] [ChartedAPI k] {X : Space k} {G : GD X}
    (x : Charted X) (g : Charted G.arr) (f : Flat G.src) : G.GoodNet where
  toCanNet := x.net f
  qs := by
    obtain ⟨U,j,a,s⟩ := x.atlas
    obtain ⟨p,hp,hcp,hk,-⟩ := a.domain
    exact x.qsMap (PerfectQP.pt p).charted _
  qc_src := g.qcMap x _
  qs_src := g.qsMap x _

end OAI.NumberTheory.Langlands.AG
