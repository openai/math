module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt

/-!
# Exterior input for the reversed cap

Interface in the physical chamber `2-2δ < r`, retarded time `|u|<2`,
in **core units**. Coordinates increase into the past of the final spacetime.
This covers input assumptions in ADS, Cap/Tube — for
extending through peel, preparing the initial history, and compactifying in a collar.

`Seed.Chamber.Ready` applies to a hyperfamily of physical metrics
in Cartesian coordinates of EF type. We need exact vacuum and
structure through every polynomial radius in `h⁻¹`. Two comparisons:

* `K` (compactified too), exactly Ricci-flat, an O(h) perturbation of
  Schwarzschild.
* A stationary, or sufficiently stationary-like, end: the exterior
  and this comparison differ negligibly at polynomially large radius.
  This comparison differs from K by O(h²), also through scri.
  This is what allows us to prescribe through scri in the early sector:
  the error will be negligible but needn't be exactly zero.

Here and in the bounds below O() allows subpower losses.
`Align.EndValid` is the compactified end predicate.

Near the ring we allow O(h²) hard oscillations. We use two linear
phases near the ring, moving the rest into the amplitudes (rapid
decay, controlled in units h in the transverse directions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra
open scoped ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

section Rates

variable [Request] [Design] [Scene]

/-- Subpower losses in h. -/
abbrev loss : Budget := Budget.subpow 0 h⁻¹

/-- Polynomial losses in the same scale. -/
abbrev poly : Budget := Budget.poly 0 h⁻¹

end Rates

namespace Chamber
open Align

abbrev Field := V 4 → Mat 4 4

def Here (δ : ℝ) (p : V 4) : Prop :=
  2 - 2 * δ < rad (sp p) ∧ |p 0 - rad (sp p)| < 2

def There (ρ : ℝ) (z : V 4) : Prop :=
  |v z| < ρ ∧ |z 0| < 2

structure KCore where
  g : Field
  endMetric : Field
  W : V 4 → T4 4

structure Vacuum (Λ : ℝ) (g : Field) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ g p
  lorentz : Lorentz (g p)
  ricci : Coord.ricci g p = Λ • g p

/-- An equation for the ring (in native Cartesian coordinates). -/
def gap (p : V 4) : ℝ := |rad (sp p) - 3| + |p 3|

/-! ## Ring chart (`Ax.polar`)

Coordinates here are t, longitude, radius, latitude.
We use true/false as labels of the positive/negative rotation. -/

abbrev Axis := Fin 4 → ℤ
abbrev Charge := Bool → Axis

def Mixed (k : Charge) : Prop := ∀ b, k b ≠ 0

structure Winding where
  depth : ℕ
  turns : Bool → Axis →+ ℤ

def speed (b : Bool) : ℝ :=
  (if b then 1 else -1) / (3 * Real.sqrt 3)

def psi (spin : ℝ) (q : V 4) : ℝ :=
  q 1 - spin * (q 0 + 2 * q 2 - 9)

def quadratic (spin : ℝ) (g : Field) (q : V 4) : ℝ :=
  let dpsi : V 4 := ![-spin, 1, -2 * spin, 0]
  bil (Coord.pullback Ax.polar g q)⁻¹ dpsi dpsi

def angle (spin : Bool → ℝ) (w : Winding) (k : Charge) (q : V 4) : ℝ :=
  ∑ b : Bool, (w.turns b (k b) : ℝ) * psi (spin b) q

def normalGap (q : V 4) : ℝ :=
  |q 2 - 3| + |q 3|

def Belt (a : ℝ) (q : V 4) : Prop :=
  |q 0 - q 2| < 2 ∧ normalGap q < a

def rate (s : ℝ) : V 4 := fun i => if i < 2 then 1 else s⁻¹

structure Bands where
  soft : Field
  amp : Charge → V 4 → Fin 4 → Fin 4 → ℂ

/-- The contribution of all hard charges. We can take the real
part after summation or before; no symmetry assumption needed.
We only use this for finitely supported coefficient lists. -/
def hard (spin : Bool → ℝ) (w : Winding) (A : Bands) : Field :=
  fun q => Matrix.of fun i j =>
    (∑ᶠ k, Complex.exp (Complex.I * angle spin w k q) * A.amp k q i j).re

structure Regular (a : ℝ) (A : Bands) : Prop where
  amp_zero : A.amp 0 = 0
  soft_cd (q) : Belt a q → ContDiffAt ℝ ∞ A.soft q
  amp_cd (k q) : Belt a q → ContDiffAt ℝ ∞ (A.amp k) q
  soft_per (q) : Belt a q → A.soft (Ax.shiftZ (2 * Real.pi) q) = A.soft q
  amp_per (k q) : Belt a q → A.amp k (Ax.shiftZ (2 * Real.pi) q) = A.amp k q

variable [Request] [Design] [Scene]

/-! ## End conditions and the K comparison -/

structure KGood (δ ρ : ℝ) (k : Hy KCore) : Prop where
  native (p : Hy (V 4)) : Ev (Here δ p) → ‖p‖ ≲ 1 →
    Ev (Vacuum 0 k.g p)
  native_approx (p : Hy (V 4)) : Ev (Here δ p) → ‖p‖ ≲ 1 →
    AllJetAt loss h (k.g - schw) p
  compact (z : Hy (V 4)) : Ev (There ρ z) →
    Ev (EndValid k.endMetric k.W z)
  compact_approx (z : Hy (V 4)) : Ev (There ρ z) →
    AllJetAt loss h (k.endMetric - schwEnd) z
  match_end (z : Hy (V 4)) : Ev (There ρ z ∧ 0 < v z) → 1 ≲ v z →
    Ev (k.endMetric z = scriPull k.g z)

structure StationGood (ρ : ℝ) (k : Hy KCore)
    (g : Hy Field) (W : Hy (V 4 → T4 4)) : Prop where
  compact (z : Hy (V 4)) : Ev (There ρ z) → Ev (EndValid g W z)
  close (z : Hy (V 4)) : Ev (There ρ z) →
    AllJetAt loss (h ^ 2) (g - k.endMetric) z

/-! ## Ring data -/

structure Speeds (g : Hy Field) (spin : Hy (Bool → ℝ)) : Prop where
  error (b : Bool) : (spin b - speed b) ≲[loss] h
  null_error (b : Bool) (q : Hy (V 4)) : Ev (|q 0 - 3| < 2 ∧ q 2 = 3 ∧ q 3 = 0) →
    quadratic (spin b) g q ≲[loss] h ^ 2

structure Tuning (w : Hy Winding) : Prop where
  many : 1 ≺ Nat.cast w.depth
  subpower : Nat.cast w.depth ≲[loss] 1
  gap (b : Bool) (k : Hy Axis) : Ev (k ≠ 0 ∧ ‖k‖ ≤ w.depth) →
    Int.cast (w.turns b k) ≐[loss] (h ^ 2)⁻¹

structure Amplitudes (a : ℝ) (w : Hy Winding) (A : Hy Bands) : Prop where
  regular : Ev (Regular a A)
  range (k : Hy Charge) : Ev (A.amp k ≠ 0) → ‖k‖ ≺ Nat.cast w.depth
  soft (q : Hy (V 4)) : Ev (Belt a q) →
    TiltAt loss (h ^ 2) (rate (h + normalGap q)) A.soft q
  hard (k : Hy Charge) (q : Hy (V 4)) : Ev (Belt a q) →
    TiltAt loss (h ^ 2) (rate h) (A.amp k) q
  mixed (k : Hy Charge) (q : Hy (V 4)) : Ev (Mixed k) → Ev (Belt a q) →
    TiltAt loss (h ^ 3) (rate h) (A.amp k) q
  rapid (k : Hy Charge) (q : Hy (V 4)) : Ev (Belt a q) → ¬ normalGap q ≲[loss] h →
    ∀ n : ℕ, AllJetAt loss (h ^ n) (A.amp k) q

/-! ## The physical metric -/

/-- Ring expansion for a difference `f`. The components on both sides
are Cartesian components evaluated in the chart (not components of
a tensor pullback). -/
def Banded (spin : Hy (Bool → ℝ)) (f : Hy Field) : Prop :=
  ∃ (a : ℝ) (w : Hy Winding) (A : Hy Bands), 0 < a ∧
    Tuning w ∧ Amplitudes a w A ∧
    ∀ q : Hy (V 4), Ev (Belt a q) → ∀ n : ℕ,
      AllJetAt loss (h ^ n)
        ((f ∘ Ax.polar) - (A.soft + hard spin w A)) q

def RingGood (k : Hy KCore) (actual : Hy Field) : Prop :=
  ∃ spin : Hy (Bool → ℝ), Speeds k.g spin ∧ Banded spin (actual - k.g)

/-- Native comparison away from the ring. -/
def Limited (δ : ℝ) (k : Hy KCore) (actual : Hy Field) : Prop :=
  ∀ p : Hy (V 4), Ev (Here δ p) → ‖p‖ ≲ 1 → 1 ≲ gap p →
    AllJetAt loss (h ^ 2) (actual - k.g) p

/-- Comparison at long range, in the compactified chart. -/
def Long (ρ : ℝ) (g actual : Hy Field) : Prop :=
  ∀ z : Hy (V 4), Ev (There ρ z ∧ 0 < v z) → 1 ≲[poly] v z →
    ∀ n : ℕ, AllJetAt loss (h ^ n) (scriPull actual - g) z

def Exact (δ : ℝ) (actual : Hy Field) : Prop :=
  ∀ p : Hy (V 4), Ev (Here δ p) → ‖p‖ ≲[poly] 1 →
    Ev (Vacuum (-3 * m ^ 2) actual p)

/-- The input predicate, with standard positive `δ` and `ρ`. -/
structure Ready (δ ρ : ℝ) (actual : Hy Field) : Prop where
  delta : δ ∈ Set.Ioc 0 0.01
  extent : 0 < ρ
  exact_metric : Exact δ actual
  comparisons : ∃ (k : Hy KCore) (g : Hy Field) (W : Hy (V 4 → T4 4)),
    KGood δ ρ k ∧ StationGood ρ k g W ∧
    Limited δ k actual ∧ RingGood k actual ∧ Long ρ g actual

end Chamber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
