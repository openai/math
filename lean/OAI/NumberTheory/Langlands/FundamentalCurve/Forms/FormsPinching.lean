module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Recovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Conditions

/-!
# Pinching interface

The conclusions of chart analysis needed for Global.Recovery. These apply equally
to the standard and middle variants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Shadow CategoryTheory Global Via

variable {k : Type} [Field k] [Points k]

namespace Desk

variable (X : Desk k)

/-- Step from one word. -/
def LocalStep (c : Step X.R) : Prop :=
  ∃ (s : Finset X.pool.I),
    let f := CommAlgCat.ofHom (X.B.word s).val
    ∃ w, Steps.map (loc f) w = c

variable [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]

/-- Observer is isometric on twist invariants. -/
def FreshTwist [X.Working] (o : X.room.Observer) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : X.B.Rows → Via.Gauge ι (Step X.R)) (x : Col ι X.P),
      (∀ p, twist X.move u p x = x) → ‖cols o.μ.toLinearMap x‖ = ‖x‖

/-- Physical pinching properties on the chart. -/
structure Features [X.Working] : Prop where
  pb (x : X.R) : X.strict x → x ∈ X.d.pb
  dmem (p : Phi X.R) : p ∈ X.board.whole.Pb → X.board.whole.val p ∈ X.room.D
  regular (c) : X.LocalStep c → X.room.Regular c
  merge (s : Finset X.pool.I) (J) :
    (∀ p : X.B.Rows, (∀ i ∈ s, p i = i) → p ∈ J) → Room.Merges X.move J
  pinch : ∃ o : X.room.Observer,
    Room.Fresh X.move o ∧ X.FreshTwist o ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Room.Pinches ι X.move o

end Desk

/-- Physical pinching interface. -/
class Pinching (k : Type) [Field k] [Points k] [HaveOmega k] [RatPSD.StepAction]
    [Points.HeightAPI k] : Prop where
  working (X : Desk k) [X.Valid] : X.Equipped → X.Working
  features (X : Desk k) [X.Working] : X.Equipped → X.Features

variable [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k] [Pinching k]

lemma Desk.Equipped.working {X : Desk k} [X.Valid] : X.Equipped → X.Working :=
  Pinching.working X

lemma Desk.Equipped.features {X : Desk k} [X.Working] : X.Equipped → X.Features :=
  Pinching.features X
