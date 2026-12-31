module

public import OAI.NumberTheory.Langlands.AG.Dormant.Spray
public import OAI.NumberTheory.Langlands.AG.Dormant.RainBuild
public import OAI.NumberTheory.Langlands.AG.Charted.ChartNet
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.Locally

/-! # Directed basis elements from the polarized base -/

public section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open _root_.CategoryTheory Space

variable (k : Type) [Field k] [ChartedAPI k] [MeshAPI k] [DressAPI k]
  [AmpleAPI] [ExtensionAPI]

lemma spray_api : MistSprayAPI k where
  spray {X} _ b {L} a P := by
    have := b.qcSepScheme
    have z := b.charted.reduced
    have d : (GD.discrete X).CanNet :=
      b.charted.net (show Flat (𝟙 X) from (OpenImm.of_isIso _).locally _)
    obtain ⟨c,h,r,i,s,v⟩ := P.regular_ample a z
    refine ⟨_, c.isOpen_range.isClosed_compl,
      by simpa using h.ne_empty, ?_⟩
    intro Y f u j t n
    have := c.isDomain_of_irreducible z h
    obtain ⟨_,w,g,E⟩ := chart_rain (L := L.pow i) d s v r n
    obtain ⟨g',F⟩ := pull_rain u g
    refine rain_splash (Y.floor.chart.net Y.floor.flat)
      (c.isOpen_range.preimage (continuous_ptMap f)) t
      ?_ g' ?_
    · intro k
      exact ((j.pow i).pow (w k)).dual
    · intro A x l
      exact F _ (E _ (Set.range_subset_iff.mpr fun p => l (Set.mem_range_self p)))

end OAI.NumberTheory.Langlands.AG.Dormant
