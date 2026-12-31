module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Bridge
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Symbol regularization

The explicit formula is inessential; see `Rough` for properties. Importantly the operator
is internal (acts index by index) and spatial and frequency smoothing are both applied.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

@[expose] public section
noncomputable section

open Torus MeasureTheory

variable {d : ℕ}

def packetBase (x : X d) : ℝ := expNegInvGlue (1 - 16 * dotProduct x x)

/-- Smooth even real window supported in the ball of radius 1/4; L²-normalized. -/
def packet (x : X d) : ℝ :=
  packetBase x / Real.sqrt (∫ y : X d, packetBase y ^ 2)

/-- Regularization mollifier in phase space. Richardson-extrapolate using dyadic dilates:
at stage n, the moments vanish through order n (except constant). -/
def moll : ℕ → Symb d ℝ
  | 0 => fun z => packet z.1 ^ 2 * packet z.2 ^ 2
  | n + 1 => fun z =>
    (2 ^ (n + 1) * 2 ^ (2 * d) * moll n ((2 : ℝ) • z) - moll n z) / (2 ^ (n + 1) - 1)

def rescale (c : Letter d → ℝ) (z : X d × X d) : X d × X d :=
  (fun i => c (.inl i) * z.1 i, fun i => c (.inr i) * z.2 i)

/-- Variable-width mollifier in both variables at costs worsened by `gap`. -/
def mollKernel (r : ℕ) (sharp : Rates d) (gap R : ℝ)
    (z w : X d × X d) : ℝ :=
  let c i := brR R z.2 ^ (sharp.cost i + gap)
  (∏ i, c i) * moll r (rescale c (w - z))

/-- Construct a smooth representative of a raw symbol through depth `r`. -/
def regularize (r : ℕ) (sharp : Rates d) (gap R : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : Symb d E) : Symb d E :=
  fun z => ∫ w, mollKernel r sharp gap R z w • a w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
