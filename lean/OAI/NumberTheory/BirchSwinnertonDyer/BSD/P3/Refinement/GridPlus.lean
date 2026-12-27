module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Held
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.EvalPlus

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open P2

open Grid

variable {I J K : Type} [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J]
  [LinearOrder K]
variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p) (m : ℕ)
variable {B : AxBlock (Axis z) I} {C : AxBlock (Axis z) J} {D : AxBlock (Axis z) K}

theorem rectLinks
    (e : I ↪ K) (f : J ↪ K) (h : B.Sub e D) (k : C.Sub f D) (d : Disjoint B.s C.s) :
    ((M.fplus m).stack e f h k d).RectLinks
      (R.apply _ (M.palettePlus m B.s)) (R.apply _ (M.palettePlus m D.s)) := by
  exact Stack.rectLinks_day _ ((M.fplus m).isPMat _) ((M.fplus m).isPMat _)
        ((M.fplus m).isPMat _) (Twist.joinMap_left_rays _ _ _ _)
        (Twist.joinMap_right_rays _ _ _ _) (M.probe_palettePlus m _)
        (M.probe_palettePlus m _) (M.probe_palettePlus m _)
        (fun _ hb => R.generated_dayRight _ ((M.palettePlus m).mono h.subset) hb)

/-- Jointly detect measured held slots on probes with passive axes removed. -/
theorem traces_held
    (e : I ↪ K) (f : J ↪ K) (h : B.Sub e D) (k : C.Sub f D) (d : Disjoint B.s C.s)
    (cov : ∀ i, i ∈ Set.range e ∨ i ∈ Set.range f) (v : Place ℚ) :
    ((M.fplus m).stack e f h k d).Traces
      (R.apply _ (M.palettePlus m B.s)) (R.apply _ (M.palettePlus m D.s)) (Held v) := by
  refine Stack.RectLinks.traces (M.rectLinks m e f h k d) ?_
  exact Deck.canClear
        ⟨(M.fplus m).frame _, _, ((M.fplus m).isPMat _).toIsSheaf⟩
        ⟨(M.fplus m).frame _, _, ((M.fplus m).isPMat _).toIsSheaf⟩
        ⟨(M.fplus m).frame _, _, ((M.fplus m).isPMat _).toIsSheaf⟩
        (h.disjoint k d) cov _ _

/-- Jointly detect measured pinned slots on probes with passive axes removed. -/
theorem traces
    (e : I ↪ K) (f : J ↪ K) (h : B.Sub e D) (k : C.Sub f D) (d : Disjoint B.s C.s)
    (cov : ∀ i, i ∈ Set.range e ∨ i ∈ Set.range f) (v : Place ℚ) :
    ((M.fplus m).stack e f h k d).Traces
      (R.apply _ (M.palettePlus m B.s)) (R.apply _ (M.palettePlus m D.s)) (Pinned v) := by
  intro _ _ _ _ hp hq
  exact M.traces_held m e f h k d cov v hp.held hq.held

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
