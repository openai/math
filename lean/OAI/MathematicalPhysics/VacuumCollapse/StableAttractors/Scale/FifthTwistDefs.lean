module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCollision

/-!
# Twisted shift tests

Used for interactions, legs and Steps.
Arc test after translation in space and demodulation at the indicated frequency.
We allow frequency varying with label; typically constant or affine.
The arc parameter `t` is in the usual domain `K.Bd 0 t`.
Velocity in **width** units (including event velocity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

@[expose] public section
noncomputable section

variable (K : Scale)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Null arc-frequency after demodulation by `φ`. -/
def Mode (φ : ℋ (ℝ → ℝ)) (f : ℋ (ℝ → E)) : Prop :=
  K.Plot .arc (fun t => Complex.exp (Complex.I * ((-φ t : ℝ) : ℂ)) • f t)

/-- Twisted shift test (for profiles). -/
def Twists (v : ℋ Y) (ω : ℋ (Y → ℝ)) (f : ℋ (ℝ → Y → E)) : Prop :=
  ∀ y : ℋ Y, K.Mode (fun t => t * ω y) (fun t => f t (y + t • v))

/-- Twisted shift test for traces. -/
def TrTwists (v : ℋ Y) (ω : ℋ (Y → ℝ)) (f : ℋ (ℝ → ℤ → Y → E)) : Prop :=
  ∀ n : ℋ ℤ, K.Twists v (fun y => n * ω y) (fun t => f t n)

/-- Frequency suitability. Includes continuous affine functions with
moderate constant and linear norm of exponent ≤ .25, e.g. dot products. -/
structure StableFreq {X : Type*} [NormedAddCommGroup X] (ω : ℋ (X → ℝ)) : Prop where
  modt (x : ℋ X) : K.Bd 0 x → K.Modt (ω x)
  fine (x y : ℋ X) : K.Bd 0 x → K.Fine 0.25 (y - x) → K.Fine 0 (ω y - ω x)

open Far

/-- Row compatibility: mismatch increment under event shift is canceled (up to
power small) by the product's frequency defect. -/
def TwistRow (r : ℋ Row) (lab : ℋ (Addr → Label)) (chirp : ℋ (Addr → Chirp))
    (d : ℋ (X 4)) (ω : ℋ (Addr → X 3 → ℝ)) : Prop :=
  ∀ x : ℋ (X 4), K.Bd 0 x → ∀ t : ℋ ℝ, K.Bd 0 t →
    K.Fine 0 (r.mismatch lab chirp (x + t • d) - r.mismatch lab chirp x +
      t * ((∑ i, sign i • ω (r.leaf i) ((lab (r.leaf i)).proj.mv x)) -
          ω r.out ((lab r.out).proj.mv x)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
