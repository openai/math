module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.ULCAT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Pass

/-! # W on a pointed ultralimit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W

variable {I : Type*}

class Uniform (X : I → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, CAT0 (X i)] [∀ i, CompleteSpace (X i)] [∀ i, WSpace (X i)] : Prop where
  regular {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι] (H : Config S ι) :
      ∃ C δ, ∀ i, Regular (X i) H C δ

variable {X : I → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CAT0 (X i)] [∀ i, CompleteSpace (X i)] [∀ i, WSpace (X i)]
    [Uniform X] (l : Ultrafilter I) (o : ∀ i, X i)

lemma exists_ul :
    ∃ _ : WSpace (UL l o), ∀ {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
      {ι : Type} [Finite ι] [Nonempty ι]
      (H : Config S ι) (x : ι → UL l o) (y : ∀ i, ι → X i),
      (∀ a, (x a).Rep (fun i => y i a)) →
        (∀ z, (solve H x z).Rep (fun i => solve H (y i) z)) ∧
        Tendsto (fun i => j H (y i)) (l : Filter I) (𝓝 (j H x)) :=
  Pass.exists_ul l o (fun H => Uniform.regular H)

instance : WSpace (UL l o) := (exists_ul l o).choose

variable {l o} {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]
    {x : ι → UL l o} {y : ∀ i, ι → X i}

lemma ul_solve (H : Config S ι) (h : ∀ a, (x a).Rep (fun i => y i a)) (z : S) :
    (solve H x z).Rep (fun i => solve H (y i) z) :=
  ((exists_ul l o).choose_spec H _ _ h).1 _

lemma ul_j (H : Config S ι) (h : ∀ a, (x a).Rep (fun i => y i a)) :
    Tendsto (fun i => j H (y i)) (l : Filter I) (𝓝 (j H x)) :=
  ((exists_ul l o).choose_spec H _ _ h).2

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
