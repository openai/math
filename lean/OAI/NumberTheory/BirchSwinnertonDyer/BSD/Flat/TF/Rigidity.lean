module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.FrequencyDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy.Width

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF

open H

variable {P K : Type} [Field K]

/-- Submodularity of width over a common basepoint. -/
lemma width_submod [DecidableEq P] (p : TF P K) (hl : p.Large)
    (s t : Finset P) (hn : (s ∩ t).Nonempty) :
    p.width (s ∩ t) + p.width (s ∪ t) ≤ p.width s + p.width t := by
  exact Copy.width_submod_impl p hl s t hn

/-- Gaussian width rigidity. -/
lemma width_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : TF E K) (hp : p.Realizes) (hl : p.Large) (s : Finset E) :
    p.width s = gwidth s := by
  exact Copy.width_eq_impl p hp hl s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
