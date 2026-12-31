module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Parcel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Clothes
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter

/-!
# Regular scalar action and clutch estimates available at a task
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Sweep Cache Detect.Signal

/-- Calibrate a bare bow using dress choices and a meter.

* `r`: normalization factor for the operation.
* `α`: aperture, `β`: width (= width of Y ticks minus the label).
* `s`: source scale.
-/
structure Engine (X : Dial) (a : Bow X.C.triCat)
    (m : Meter) (r α β s : ℝ) : Prop where
  ok : m.OK
  aperture : 0 ≤ α
  rate : 0 < r
  pocket : Pocket (heights X) a s
  clutch : m.Clutches X X a.T.obj α β r

variable {M : Type} {X Y : Dial}

/-- For `m.g ≤ G.g`, visibility threshold budget. -/
def thresholdCost (m : Meter) (α β : ℝ) : ℝ := m.R * (α+|β|)

/-- Sufficient calibration for T visibility. -/
def Parcel.Powered (u : Parcel M X Y) (τ : Task M) (m : Meter) : Prop :=
  ∀ (y : ℚ) (b : Nick M X.C X.C), b ∈ (u τ).T y →
    ∃ s : ℝ, Engine X (cashBow τ.mask b) m (u τ).rate τ.a ((y : ℝ)-τ.label) s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
