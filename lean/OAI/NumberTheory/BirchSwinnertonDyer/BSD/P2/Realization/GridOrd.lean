module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Held
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalOrd

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open Grid

variable {I J K : Type} [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J]
  [LinearOrder K]
variable (R : Realization) [R.World] (m : ℕ) [NeZero m]
variable {B : AxBlock ℝ I} {C : AxBlock ℝ J} {D : AxBlock ℝ K}

theorem rectLinks
    (e : I ↪ K) (f : J ↪ K) (h : B.Sub e D) (k : C.Sub f D) (d : Disjoint B.s C.s) :
    ((R.framem m).stack e f h k d).RectLinks
      (R.apply m (R.paletteMod m B.s)) (R.apply m (R.paletteMod m D.s)) := by
  exact Stack.rectLinks_day _ ((R.framem m).isPMat _) ((R.framem m).isPMat _)
        ((R.framem m).isPMat _) (Twist.joinMap_left_rays _ _ _ _)
        (Twist.joinMap_right_rays _ _ _ _) (R.probe_paletteMod m _)
        (R.probe_paletteMod m _) (R.probe_paletteMod m _)
        (fun _ hb => R.generated_dayRight _ ((R.paletteMod m).mono h.subset) hb)

/-- Jointly detect measured held slots on probes with passive axes removed. -/
theorem traces_held
    (e : I ↪ K) (f : J ↪ K) (h : B.Sub e D) (k : C.Sub f D) (d : Disjoint B.s C.s)
    (cov : ∀ i, i ∈ Set.range e ∨ i ∈ Set.range f) (v : Place ℚ) :
    ((R.framem m).stack e f h k d).Traces
      (R.apply m (R.paletteMod m B.s)) (R.apply m (R.paletteMod m D.s)) (Held v) := by
  refine Stack.RectLinks.traces (R.rectLinks m e f h k d) ?_
  exact Deck.canClear
        ⟨(R.framem m).frame _, _, ((R.framem m).isPMat _).toIsSheaf⟩
        ⟨(R.framem m).frame _, _, ((R.framem m).isPMat _).toIsSheaf⟩
        ⟨(R.framem m).frame _, _, ((R.framem m).isPMat _).toIsSheaf⟩
        (h.disjoint k d) cov _ _

/-- Jointly detect measured pinned slots on probes with passive axes removed. -/
theorem traces
    (e : I ↪ K) (f : J ↪ K) (h : B.Sub e D) (k : C.Sub f D) (d : Disjoint B.s C.s)
    (cov : ∀ i, i ∈ Set.range e ∨ i ∈ Set.range f) (v : Place ℚ) :
    ((R.framem m).stack e f h k d).Traces
      (R.apply m (R.paletteMod m B.s)) (R.apply m (R.paletteMod m D.s)) (Pinned v) := by
  intro _ _ _ _ hp hq
  exact R.traces_held m e f h k d cov v hp.held hq.held

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
