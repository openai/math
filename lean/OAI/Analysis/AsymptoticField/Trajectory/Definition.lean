module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions

/-!
# Motion and variation estimates

For exterior regions in Paper II §A18 (including the bore transit of §A11)
and later applications. Besides stability of exact trajectories, we need
the same estimates even with errors **in both** trajectory and variation.
These error bounds are pointwise in the sharp norm, as are polynomial
growth conclusions. The disturbances needn't be correlated with each
other and don't come from differentiating trajectories.

See `CCurve.Tracks`, `CCurve.Linearizes`, `CCurve.Calm` and `CTrail`.
The last is for the case of potentially *exponential* growth.

See also:
* `VGap`: comparing velocities at a point to first order;
* `Tether`: stability by moving coordinates;
* `CVehicle`, `CMask`: coarse regularity conditions, for shadowing.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Trajectory
open scoped FastCol
open Set Filter
open scoped Topology

/-! ## Path and variation estimates -/

/-- Curve with chosen velocity (derivative); used on intervals. -/
structure CCurve [Scale] (E : Type) where
  val : 𝓡 → E
  d : 𝓡 → E

variable [Scale]

namespace CCurve

variable {E : Type}

instance : CoeFun (CCurve E) (fun _ => 𝓡 → E) := ⟨val⟩

variable {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- A differentiable NI curve with NI derivative. -/
structure Reg (x : CCurve E) (I : Set 𝓡) : Prop where
  ni : NearlyInternalOn x I
  ni_d : NearlyInternalOn x.d I
  deriv : ∀ s ∈ I, HasDerivWithinAt x (x.d s) I s

/-- Tracks a trajectory up to a given pointwise error. -/
structure Tracks (x : CCurve E) (I : Set 𝓡) (ε : ℝ) (v : 𝓡 → E → E) : Prop extends Reg x I where
  err : ∀ s ∈ I, ‖x.d s - v s (x s)‖ ≤ ε

/-- Tracks a variation equation up to a relative error. We usually take
`A := clin v x`, along some (possibly perturbed) trajectory `x`. -/
structure Linearizes (y : CCurve E) (I : Set 𝓡) (ε : ℝ) (A : 𝓡 → E → E) : Prop extends Reg y I where
  err : ∀ s ∈ I, ‖y.d s - A s (y s)‖ ≤ ε * ‖y s‖

/-- Polynomial growth bound on subintervals with a given relative error.
Similar to `LinStable`, but concerns errors as well, applies both
ways in time, doesn't bundle regularity of the coefficient, and
specializes to the variation equation.
-/
def Calm (x : CCurve E) (I : Set 𝓡) (ε : ℝ) (v : 𝓡 → E → E) (M : ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, ∀ y : CCurve E, y.Linearizes (uIcc s t) ε (clin v x) →
  ‖y t‖ ≤ M * ‖y s‖

end CCurve

/-- To treat estimates allowing exponential growth, represent a
variation as $e^h y$ where exponential is understood only formally.
Thus need not assume this factor exists in Col. For instance one could
normalize $y$ to unit length and track all growth via $h$ instead. -/
structure CTrail where
  x : CCurve AsymptoticVector3
  y : CCurve AsymptoticVector3
  h : CCurve 𝓡

namespace CTrail

structure Along (p : CTrail) (I : Set 𝓡) (ε : ℝ)
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  track : p.x.Tracks I ε v
  y_reg : p.y.Reg I
  h_reg : p.h.Reg I
  ne : ∀ s ∈ I, p.y s ≠ 0
  err : ∀ s ∈ I,
    ‖p.y.d s + p.h.d s • p.y s - clin v p.x s (p.y s)‖ ≤ ε * ‖p.y s‖

/-- Logarithmic size of the variation. -/
def amount (p : CTrail) (s : 𝓡) : 𝓡 :=
  p.h s + clog (dotProduct (p.y s) (p.y s)) / 2

end CTrail

/-- Log-growth budget (in both directions). -/
def CTrail.Bill (p : CTrail) (I : Set 𝓡) (B : ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ‖p.amount b - p.amount a‖ ≤ B

/-! ## Velocity comparison and moving coordinates -/

/-- Value and (defined) spatial derivative comparisons, at a spacetime point. No
differentiability included here since the variation estimates don't require that. -/
def VGap (u v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (ε : ℝ) (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  ‖u t x - v t x‖ ≤ ε ∧ ∀ h, ‖dirDerivWithin univ h (u t) x - dirDerivWithin univ h (v t) x‖ ≤ ε * ‖h‖

/-- Coordinates G preserved by velocity u, with forward and reverse
derivative cost P, on a spacetime set S. This expresses stability
without having to provide actual inverse maps. See `Trajectory.Mapper`. -/
structure Tether (G u : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (S : Set (𝓡 × AsymptoticVector3)) (P : ℝ) : Prop where
  one_le : 1 ≤ P
  reg : ∃ U, IsOpen U ∧ S ⊆ U ∧ RegularOn (Function.uncurry G) U
  /-- Advection equation on spatial neighborhoods (no time neighborhood needed). -/
  advect ⦃t x⦄ (hx : (t, x) ∈ S) : ∀ᶠ y in 𝓝 x,
    dirDerivWithin univ ((1, u t y) : 𝓡 × AsymptoticVector3) (Function.uncurry G) (t, y) = 0
  space ⦃t x⦄ (hx : (t, x) ∈ S) : RegularAt (u t) x
  forward ⦃t x⦄ (hx : (t, x) ∈ S) (h) : ‖dirDerivWithin univ h (G t) x‖ ≤ P * ‖h‖
  backward ⦃t x⦄ (hx : (t, x) ∈ S) (h) : ‖h‖ ≤ P * ‖dirDerivWithin univ h (G t) x‖
  second ⦃t x⦄ (hx : (t, x) ∈ S) (h k) :
    ‖dirDerivWithin univ h (dirDerivWithin univ k (G t)) x‖ ≤ P * ‖h‖ * ‖k‖

/-! ## Coarse regularity -/

/-- Coarse regularity of a reference field, for linearization
and shadowing (need no *time* derivatives). -/
structure CVehicle (I : Set 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (M : ℝ) : Prop where
  ni : NearlyInternalOn (Function.uncurry v) (I ×ˢ univ)
  ni_d : NearlyInternalOn (fun p : (𝓡 × AsymptoticVector3) × AsymptoticVector3 =>
    fderiv 𝓡 (v p.1.1) p.1.2 p.2) ((I ×ˢ univ) ×ˢ univ)
  value {t} : t ∈ I → ∀ x, ‖v t x‖ ≤ M
  d {t} : t ∈ I → ∀ x h, ‖fderiv 𝓡 (v t) x h‖ ≤ M * ‖h‖
  quad {t} : t ∈ I → ∀ x y, ‖v t y - v t x - fderiv 𝓡 (v t) x (y - x)‖ ≤ M * ‖y - x‖ ^ 2
  d_lip {t} : t ∈ I → ∀ x y h,
    ‖fderiv 𝓡 (v t) y h - fderiv 𝓡 (v t) x h‖ ≤ M * ‖y - x‖ * ‖h‖

/-- A spacetime mask; seal levels needn't be differentiable. -/
structure CMask (I : Set 𝓡) (f : 𝓡 → AsymptoticVector3 → 𝓡) (M : ℝ) : Prop where
  ni : NearlyInternalOn (Function.uncurry f) (I ×ˢ univ)
  range {t} : t ∈ I → ∀ x, f t x ∈ Icc 0 1
  lip {t u} : t ∈ I → u ∈ I → ∀ x y, ‖f t x - f u y‖ ≤ M * max ‖t - u‖ ‖x - y‖

end Trajectory

end

end OAI.Analysis.AsymptoticField
