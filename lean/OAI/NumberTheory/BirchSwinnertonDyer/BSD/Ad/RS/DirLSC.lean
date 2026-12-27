module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CATBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirLSC.LSCProof

/-! # Lower semicontinuity of Dirichlet energy on open sets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

variable {ι : Type*} {l : Filter ι} {M : Type*} [MetricSpace M] [CAT0 M]

variable {X : Type} [TopologicalSpace X] [Surface X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]

lemma dir_lsc {F : ι → X → M} {f : X → M} {u : Set X}
    (hu : IsOpen u) (hf : ∀ x ∈ u, NiceAt f x)
    (hF : ∀ᶠ i in l, ∀ x ∈ u, NiceAt (F i) x)
    (hc : TendstoLocallyUniformlyOn F f l u) :
    (dir M).mass f u ≤ liminf (fun i ↦ (dir M).mass (F i) u) l := by
  exact DirLSC.dir_lsc hu hf hF hc

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
