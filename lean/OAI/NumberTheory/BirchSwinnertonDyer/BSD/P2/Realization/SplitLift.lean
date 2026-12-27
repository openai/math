module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Dispatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.SplitDefs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits


namespace BSD.P2.Realization

open Probe Box _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable (R : Realization)

variable {D E : R.Rect} {U T : R.B.Privacy}
variable {l : D ≤ E}

theorem exists_dispatch (w : R.SplitWitness D E (inc R.rectW l) U T) :
    ∃ f, R.Dispatch D E (inc R.rectW l) f U T ∧ R.Descended f := by
  exact w.exists_dispatch

variable {R}

def SplitWitness.solution (w : R.SplitWitness D E (inc R.rectW l) U T) :
    R.rectW.obj D ⟶ R.rectW.obj E := (R.exists_dispatch w).choose

lemma SplitWitness.solves (w : R.SplitWitness D E (inc R.rectW l) U T) :
    R.Dispatch D E (inc R.rectW l) w.solution U T := (R.exists_dispatch w).choose_spec.1

lemma SplitWitness.descended (w : R.SplitWitness D E (inc R.rectW l) U T) :
    R.Descended w.solution := (R.exists_dispatch w).choose_spec.2

end BSD.P2.Realization

namespace BSD.P2.Realization
open Probe Box _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable (R : Realization) {ι : Type} {b : Budget ι}
variable {D E : ι → R.Rect} {U T : ι → R.B.Privacy}

variable {f : ∀ i, R.rectW.obj (D i) ⟶ R.rectW.obj (E i)}
variable {g : ∀ i, R.rectW.obj (D i) ⟶ R.rectW.obj (E i)}

theorem good_dispatch (hD : Fast b D) (hE : Fast b E)
    (hg : R.plot.Good b (fun i => (g i).matrix))
    (w : ∀ i, R.SplitWitness (D i) (E i) (g i) (U i) (T i))
    (d : ∀ i, R.Dispatch (D i) (E i) (g i) (f i) (U i) (T i)) :
    R.plot.Good b (fun i => (f i).matrix) := by
  exact R.good_dispatch_impl hD hE hg w d

/-- A power-saving bound on digit costs gives an efficient plot. -/
theorem good_of_boxEstimate (hD : Fast b D) (hE : Fast b E)
    {C L : ι → ℝ} (hC : ScaledModerate b.v b.T C) (hL : ScaledModerate b.v b.T L)
    (k : ℕ)
    (h : ∀ i (t r : ℝ), 2 ≤ t → 0 < r → ∀ m, 1 < m →
      R.digitCost (R.readLabel (f i)) m r (C i * r * t ^ k) ≤ ENNReal.ofReal (L i / t))
    (hd : ∀ i, R.Descended (f i)) :
    R.plot.Good b (fun i => (f i).matrix) := by
  exact R.good_of_boxEstimate_impl hD hE hC hL k h hd

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
