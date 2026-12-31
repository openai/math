module

public import OAI.NumberTheory.Langlands.EN.PullWorld
public import OAI.NumberTheory.Langlands.EN.GoodWorld
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.PullControl
import OAI.NumberTheory.Langlands.EN.PullSplit

/-! # World axioms after repetitions -/

public section

namespace OAI.NumberTheory.Langlands.EN

variable {K L : LabelKit} {V : Type} {W : World L V} {F : KitFun K L}

private theorem push_cost (W : World L V) [WorldLaw W] {A B : Lab L}
    (e : Lab.Gate A B) (s : Finset V) (z : ∀ v, State (W.loc v) A) (x : State W.gen A) :
    W.localCost s (fun v => push e (z v)) (push e x) = W.localCost s z x := by
  unfold World.localCost baseCost
  rw [WorldLaw.height_push]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (Solar.J_push ..)

/-- Split cost projection respects repeats, intertwining the two versions
of the product label along the repetition gate. -/
instance [WorldLaw W] [SplitCost W] : SplitCost (W.pull F) where
  le {A B} s z hz x := by
    have h (x : State (W.pull F).gen (A.prod B)) :
        (W.pull F).localCost s z x =
          W.localCost s (fun v => repeated₂ (z v)) (repeated₂ x) :=
      (push_cost W (F.mul A B).symm s (fun v => repeated (z v)) (repeated x)).symm
    rw [h, h x, repeated₂_splitProj]
    exact SplitCost.le s _ (fun v => (hz v).repeated₂) _

instance [GoodWorld W] : GoodWorld (W.pull F) where
  splitGen := inferInstanceAs (Split (W.gen.pull F))
  splitLoc v := inferInstanceAs (Split ((W.loc v).pull F))
  controlGen := inferInstanceAs (Control (W.gen.pull F))
  controlLoc v := inferInstanceAs (Control ((W.loc v).pull F))

end OAI.NumberTheory.Langlands.EN
