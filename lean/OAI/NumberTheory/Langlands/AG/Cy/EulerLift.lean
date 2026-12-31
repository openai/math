module

public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.EulerCut
import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding

/-! # Reading supported Euler cuts on cycles -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Cy

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [CycleAPI k] [FlatAPI k] [TotalChowAPI k]
  {X Y : Space k} [Good X] {E : QC X} {r : ℕ} {f : Y ⟶ X} {S : Set X.Pt}

lemma eulerAt_eval (he : E.HasRank r) {s : E.Sec}
    (hf : Carries f S) (hz : s.zeroSet ⊆ S)
    {x : Cy X} {y : Cy Y} (h : eCut s x = push f y) :
    (eulerAt s f).eval (classMap X x) = classMap Y y := by
  have hi := locus.proper hf.closed
  have ha := hf.bequiv.proper
  have hb := s.zerosIn_proper he hz
  have := hi.rep.source
  have := ha.rep.source
  have := hb.rep.source
  have e : push hf.map y = push (s.zerosIn hz) (cut (euler s) x) := by
    apply push_injective hi (injective_ptMap _)
    rw [← push_comp ha hi,← push_comp hb hi,hf.map_incl,s.zerosIn_incl,← h]
    rfl
  apply (hf.bequiv.bijective (.id_horiz _)).1
  rw [← classMap_push ha,e,classMap_push hb,classMap_cut,
    ← Op.post_eval _ ha hi.rep (e := hf.map_incl),eulerAt_map he s hf hz,eulerOn_of s hz,
    Op.post_eval _ hb hi.rep]

end OAI.NumberTheory.Langlands.AG.Cy
