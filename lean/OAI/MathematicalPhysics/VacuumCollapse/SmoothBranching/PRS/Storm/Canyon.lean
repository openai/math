module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Axis concentrations for a mild wave on a chamber (PRS III.G1)

`Reach` specifies weights permitted by the local energy estimates. Each patch
has at worst the inverse-radius singularity associated with one timelike axis;
we do not specify the axis patches in advance.

`Steeply`, `Rifting`, `Across` compare a principal part, also first-order
coefficients, and a full operator respectively. Arguments are:

* a standardness level `n`;
* a large parameter `K` (typically `Huge n K`);
* a radial weight `R`;
* a reference (typically `Std n`) and then the actual object.

Regularity, periodicity, etc. are separate assumptions.

Throughout, the principal matrix (`canyonA`) is in the convention with
time-time entry −1; the wave operator is in residual convention (coefficient
of the second time derivative +1).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open WJ Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- On a patch, the inverse of `R` is either bounded or controlled by the
inverse of `1/K` plus spatial distance to the moving centre `z`, i.e.
`1/R ≤ B/(1/K + distance)`. The motion agrees approximately with the
normal for `A`. -/
def ReachAt (K : ℝ) (R : V 4 → ℝ) (A : V 4 → Mat 4 4)
    (B δ : ℝ) (x : V 4) : Prop :=
  (∀ y, ‖y - x‖ < B⁻¹ → B⁻¹ ≤ R y) ∨
  ∃ z : ℝ → V 3,
    (∀ t, |t - x 0| < B⁻¹ → ContDiffAt ℝ 1 z t ∧
      ‖deriv z t + (fun i => A (tx t (z t)) 0 i.succ)‖ ≤ δ) ∧
    ∀ y, ‖y - x‖ < B⁻¹ → K⁻¹ + ‖sp y - z (y 0)‖ ≤ B * R y

structure Reach (K : ℝ) (R : V 4 → ℝ) (A : V 4 → Mat 4 4) (B δ : ℝ) : Prop where
  one : 1 ≤ B
  pos : ∀ x, 0 < R x
  bound : ∀ x, R x ≤ B
  patches : ∀ x, ReachAt K R A B δ x

/-- Error for low coefficients: tiny plus a power saving over radius.
Uniform splitting, but no regularity required of the splitting. -/
def Slips {E : Type*} [SeminormedAddCommGroup E]
    (n : ℕ) (K : Hy ℝ) (R : Hy (V 4 → ℝ))
    (f₀ f : Hy (V 4 → E)) : Prop :=
  ∃ m : Hy (V 4 → E), ∀ x : Hy (V 4),
    ‖m x - f₀ x‖ ≺[Budget.level n] 1 ∧
    R x * ‖f x - m x‖ ≺[Budget.subpow n K] 1

/-- Principal matrices also compose through an intermediate field of frames
`A`, C¹-close to the reference; axes for this intermediate. The actual matrix
is close to `A` in value with a power saving. -/
structure Steeply (n : ℕ) (K : Hy ℝ) (R : Hy (V 4 → ℝ))
    (a₀ a : Hy (V 4 → Mat 4 4)) : Prop where
  frames : ∃ (A : Hy (V 4 → Mat 4 4)) (B δ : Hy ℝ),
    Std n B ∧ δ ≺[Budget.subpow n K] 1 ∧
    Ev (Reach K R A B δ ∧ ContDiff ℝ 1 A ∧ ∀ x, GoodA (A x)) ∧
    ∀ x : Hy (V 4),
      ‖j1 A x - j1 a₀ x‖ ≺[Budget.level n] 1 ∧
      ‖a x - A x‖ ≺[Budget.subpow n K] 1
  grad : Slips n K R (SmoothBranching.grad a₀) (SmoothBranching.grad a)

variable {I : Type*}

abbrev canyonA (L : Ground (LC I ℝ)) (x : V 4) := (L.uncurry x).a
abbrev canyonB (L : Ground (LC I ℝ)) (x : V 4) := (L.uncurry x).b
abbrev canyonC (L : Ground (LC I ℝ)) (x : V 4) := (L.uncurry x).c

variable [Fintype I]

/-- Principal and first-order. -/
structure Rifting (n : ℕ) (K : Hy ℝ) (R : Hy (V 4 → ℝ))
    (L₀ L : Hy (Ground (LC I ℝ))) : Prop where
  a : Steeply n K R (canyonA L₀) (canyonA L)
  b : Slips n K R (canyonB L₀) (canyonB L)

/-- Full operator with mild potential. -/
structure Across (n : ℕ) (K : Hy ℝ) (R : Hy (V 4 → ℝ))
    (L₀ L : Hy (Ground (LC I ℝ))) : Prop extends Rifting n K R L₀ L where
  c : Slips n K R (canyonC L₀) (canyonC L)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
