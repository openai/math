module

public import OAI.NumberTheory.Langlands.AG.Gr.Stage
public import OAI.NumberTheory.Langlands.AG.GD.Approximate

/-! # Approximation criterion for group actions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

class StageAPI (k : Type) [Field k] : Prop where
  rug (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {G X : Space k} [Gr G] {a : Ac G X} :
    Actor G → a.Stage → (a.perfection p).Rug p
  approx [Infinite k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {G X : Space k} [Gr G] {a : Ac (G.perfection p) X} :
    Actor G → a.Rug p → GD.Approximable p a.gd
  stage_of_affine {G X : Space k} [Gr G] (a : Ac G X) :
    QP X → Smooth (toPt X) → (∃ d, PureDim X d) → IsAffine X → a.Stage

lemma Ac.Stage.approx {k : Type} [Field k] [Infinite k] [StageAPI k]
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {G X : Space k} [Gr G] {a : Ac G X} (ha : a.Stage) (hG : Actor G) :
    GD.Approximable p (a.perfection p).gd :=
  StageAPI.approx hG (StageAPI.rug p hG ha)

end OAI.NumberTheory.Langlands.AG.Gr
