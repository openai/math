module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Certificate of full crossing

Ray input used in the long stationary phase calculation of Ci. The two
endpoint charts are `Bow.src` and `.dst`. The mixed ray problem prescribes
the final point and, at the initial cut, transverse coordinates and unit
longitudinal momentum.

`FullBVP` requires a family of solutions with sharp *values*, including
a Jacobian estimate (the small size of this Jacobian is essential for the
amplification factor), on a fixed patch. Stability against kicks ensures
that points with small phase gradient will be localized to these solutions;
we'll also use it for the inverse Hessian bound. The version here takes the
aperture condition for this stability **only at the endpoints**.

See Ci2 and Hb4. The definitions in this file are for the ray input itself,
not any higher-order regularity needed of the ambient geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section

noncomputable section

open Bichar Ultra Param
open scoped Matrix

/-- Relative time and transverse at src; full local coordinates at dst. -/
abbrev Aim := V 3 × V 4

/-- Proposed solution family; `u` is the label at src. -/
structure Bow where
  src : Face
  dst : Face
  g : Met
  u : Aim → ℝ
  start : Aim → Phase
  deriving Inhabited

namespace Bow

variable (b : Bow) (w : Aim)

def l := b.src.center 0 + w.1 0
def r := b.dst.center 0 + w.2 0

def times := Set.Icc (b.l w) (b.r w)

def path : ℝ → Phase := ray b.g (b.l w) (b.start w)
def finish : Phase := b.path w (b.r w)

def inPos (v : ℝ) : V 3 := b.src.pos (w.1 0) (tx v (sp w.1))
def outPos : V 3 := b.dst.pos (w.2 0) (sp w.2)

def cot (v : ℝ) (k : V 3) : V 3 :=
  k ᵥ* jacmat (b.src.pos (w.1 0)) (tx v (sp w.1))

/-- Inbound data on the phase space recovered by backward flow. -/
def ingress : V 3 :=
  tx (b.u w) (sp (b.cot w (b.u w) (b.start w).2))

/-- Jacobian of ingress with respect to final spatial chart coordinates. -/
def jac :=
  (jacmat (fun z => b.ingress (w.1, tx (w.2 0) z)) (sp w.2)).det

def rayGap (f : ℝ → Phase) (t : ℝ) : ℝ :=
  ‖normed (f t) - normed (b.path w t)‖

end Bow

def covGrad (f : Face) (t : ℝ) (y : V 3) : V 3 :=
  fun i => pd i (fun x => f.phase (tx t x)) y

@[upar_def] def overshoot : Hy ℝ := 0.05 / Λ

variable [Scale]

local notation "yc" => Budget.level YY

structure OnTarget (b : Hy Bow) (δ E : Hy ℝ) (w : Hy Aim) : Prop where
  lives : Ev (Lives b.g (b.l w) (b.start w) (b.r w))
  freq (t : Hy ℝ) : Ev (t ∈ b.times w) → ‖(b.path w t).2‖ ≐[sub] 1
  atLeft : Ev ((b.start w).1 = b.inPos w (b.u w))
  unit : Ev (b.cot w (b.u w) (b.start w).2 0 = 1)
  atRight : Ev ((b.finish w).1 = b.outPos w)
  diff : Ev (DifferentiableAt ℝ b.start w)
  diffLabel : Ev (DifferentiableAt ℝ b.u w)
  label : b.u w - (sp w.2 0 + δ) ≲[sub] hh ^ (1 + overshoot)
  left :
    ‖(b.start w).2 - covGrad b.src (b.l w) (b.start w).1‖ ≲[sub] hh ^ (1 + overshoot)
  right :
    ‖(b.finish w).2 - covGrad b.dst (b.r w) (b.finish w).1‖ ≲[sub] hh ^ (1 + overshoot)
  jac : b.jac w ≐[yc] E ^ 2

/-- Test string with aperture `θ`, error `ε`, and input label `v`. -/
structure Sighting (b : Hy Bow) (w : Hy Aim) (θ ε : Hy ℝ)
    (f : Hy (ℝ → Phase)) (v : Hy ℝ) : Prop where
  tiny : ε ≺[sub] 1
  through : Ev (∀ t ∈ b.times w, rad (f t).1 ≤ 0.13265 ∧ (f t).2 ≠ 0)
  kick (s t : Hy ℝ) :
    Ev (s ∈ b.times w) → Ev (t ∈ b.times w) → t - s ≲[yc] 1 →
    ‖(f t).1 - (ray b.g s (f s) t).1‖ +
      ‖(f t).2 - (ray b.g s (f s) t).2‖ / ‖(f s).2‖ ≲[sub] ε
  label : Ev (|v - b.u w| ≤ θ)
  left : Ev (b.rayGap w f (b.l w) ≤ θ)
  right : Ev (b.rayGap w f (b.r w) ≤ θ)
  atLeft : ‖(f (b.l w)).1 - b.inPos w v‖ ≲[sub] ε
  unit : b.cot w v (f (b.l w)).2 0 - 1 ≲[sub] ε
  atRight : ‖(f (b.r w)).1 - b.outPos w‖ ≲[sub] ε

def Stability (b : Hy Bow) (w : Hy Aim) (θ : Hy ℝ) (narrow : Bool) : Prop :=
  ∀ (ε : Hy ℝ) (f : Hy (ℝ → Phase)) (v : Hy ℝ), Sighting b w θ ε f v →
    (narrow = true → Ev (∀ t ∈ b.times w, b.rayGap w f t ≤ θ)) →
    v - b.u w ≲[sub] ε ∧
      ∀ t : Hy ℝ, Ev (t ∈ b.times w) → ‖f t - b.path w t‖ ≲[sub] ε

/-- `δ` is the shift between labels; `E` sets the Jacobian size.
Stability may ask for narrow tube throughout the trajectory (`LocalBVP`),
or assume only endpoint apertures (`FullBVP`). -/
def Bow.Solved (b : Hy Bow) (δ E : Hy ℝ) (narrow : Bool) : Prop :=
  ∃ θ : Hy ℝ, Std YY θ ∧ Ev (0 < θ) ∧
    ∀ w : Hy Aim, Ev (‖w‖ ≤ θ) → OnTarget b δ E w ∧ Stability b w θ narrow

abbrev LocalBVP (b : Hy Bow) (δ E : Hy ℝ) := Bow.Solved b δ E true
abbrev FullBVP (b : Hy Bow) (δ E : Hy ℝ) := Bow.Solved b δ E false

/-- Successful rays stay inside a given spatial radius. -/
def Bow.Inner (b : Hy Bow) (R : Hy ℝ) : Prop :=
  ∃ θ : Hy ℝ, Std YY θ ∧ Ev (0 < θ ∧ ∀ w : Aim, ‖w‖ ≤ θ →
    ∀ t ∈ b.times w, rad (b.path w t).1 ≤ R)

/-- Limited distortion on subintervals, allowing an exponential in the
subinterval length. -/
def Bow.Ratio (b : Hy Bow) : Prop :=
  ∃ θ : Hy ℝ, Std YY θ ∧ Ev (0 < θ) ∧
    ∀ w : Hy Aim, Ev (‖w‖ ≤ θ) →
      ∀ s t : Hy ℝ, Ev (s ∈ b.times w) → Ev (t ∈ b.times w) →
        ‖(b.path w t).2‖ ≲[yc] ‖(b.path w s).2‖ * Real.exp |t - s|

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
