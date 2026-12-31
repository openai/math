module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue.Ring
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Crop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalPull

/-! # Passing joint order through capped restrictions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue
open Arith

variable [HaveSys] [GoodModelAPI]
    {I : Type} {U : UFrame I} {R S : Arith} [R.Full]
    {p : Passage U (fun _ => R) S} {v : R.Place} {w : S.Place}
    (br : PlaceBridge p (fun _ => v) w)
    {Ω J : Type} {t : Cue Ω}
    {f : I → J → Act v.system Ω}

def cap (a : Act v.system Ω) (c : Crop a.A) (b : ℝ) : Act v.system Ω where
  A := c.out
  x u := c.cap _ (a.x u) b

omit [GoodModelAPI] in
lemma Ready.cap {x} (h : t.Ready U.f f x) (c : ∀ i, Crop (x i).A) (b) :
    t.Ready U.f f (fun i => cap (x i) (c i) b) := by
  have a : t.Ready U.f f (fun i =>
      ⟨(c i).row, fun u => v.pull (c i).sat ((x i).x u)⟩) := by
    intro z hz
    refine (h z hz).mono fun i => ?_
    exact t.restrict (fun u => v.pull_slot (c i).sat ((x i).x u))
  apply meet (A := fun i => (c i).out) (a := fun i u => (c i).localize v ((x i).x u))
    (b := fun _ _ => shift 0 b)
  · have k := a.mul (static (fun i => (c i).tensor) (fun _ => 0))
    exact k
  · exact static (fun i => (c i).out) (fun _ => shift 0 b)

def Arrives (x : I → Act v.system Ω) (y : Act w.system Ω) : Prop :=
  End br x y ∨ ∃ (c : ∀ i, Crop (x i).A) (b : ℝ), End br (fun i => cap (x i) (c i) b) y

/-- Input by input, either pass directly (spectator) or restrict and
cap, with the witnessing row bridge for convergence fixed over Ω.
Then opposite joint order passes. -/
theorem pass_joint {g : J → Act w.system Ω}
    (h : ∀ j, Arrives br (fun i => f i j) (g j)) (hf : t.OftenJoint U.f f) : t.Joint g := by
  have k (j) : ∃ z, t.Ready U.f f z ∧ End br z (g j) := by
    rcases h j with hx | ⟨c,b,hx⟩
    · exact ⟨_,ready_leaf j,hx⟩
    · exact ⟨_,(ready_leaf j).cap c b,hx⟩
  choose z hz he using k
  exact OftenJoint.end_joint br (f := fun i j => z j i) (hf.transform hz) he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue
