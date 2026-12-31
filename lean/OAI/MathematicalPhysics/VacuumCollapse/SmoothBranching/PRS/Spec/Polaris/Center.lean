module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.State
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo

/-!
# Center columns (PRS I.C; SB Rb)

Interface to the flat-space construction. Includes a global (interior cone)
solution for each column combination, at every frequency with nonnegative real
part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Sphere
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Tempo
sb_fix_matrix

def island : Set (V 4) := {x | rad (sp x) < x 0}

/-- Minkowski panel; the scale-increasing direction has positive time. -/
def garden : Panel where
  point t n := tx (Real.exp (-t.1) * (1 + 1 / t.2)) ((Real.exp (-t.1) / (-t.2)) • n)

def belt : Set ℝ := Ioo (-4.5) (-2)
def kFlat (y : ℝ) : ℝ := y + 1
def qFlat (y : ℝ) : ℝ := -(y * (y + 2) / 2)
def lFlat (y : ℝ) : ℝ := 1 / (-y)

/-- Cartesian metric linearization in the cone, in a specified EF gauge on
the annulus. -/
structure FlatPatch {m : ℕ} (z : ℂ) (M : ℝ → State m) : Prop where
  smooth : ContDiffOn ℝ ∞ M belt
  gradient : ∀ y ∈ belt, HasDerivAt (fun t => (M t).1) (du (lFlat y) (M y)) y
  patch : ∃ h : V 4 → CMat 4 4,
    (∀ x ∈ island, ∀ t : ℝ, h (Real.exp t • x) = Complex.exp (z * t) • h x) ∧
    ∀ i : Fin 2, let f := realMat i ∘ h
      (∀ x ∈ island, ContDiffAt ℝ ∞ f x ∧ (f x).IsSymm ∧
        deriv (fun t : ℝ => Coord.ricci ((fun _ => eta 4) + t • f) x) 0 = 0) ∧
      ∀ y ∈ belt, ∀ (s : ℝ) (g : SO),
        pull (f (garden.atFrame (s, y) g)) (garden.frame (s, y) g) =
          (Real.exp (-s) / (-y)) ^ 2 •
            realMat i (Complex.exp (-z * s) • Polar.eval (qFlat y) g (M y).1)

abbrev Seed (m : ℕ) := ℂ → (Column m →L[ℂ] State m)

/-- Family of center columns as read at radial coordinate y=-4. -/
structure Seeds (m : ℕ) (seed : Seed m) : Prop where
  entire : Differentiable ℂ seed
  solves : ∀ z : ℂ, 0 ≤ z.re → ∀ V : Column m,
    ∃ M : ℝ → State m, FlatPatch z M ∧ M (-4) = seed z V
  vacuum : ∀ z : ℂ, 0 ≤ z.re → ∀ u : Polar m,
    ∃ (V : Column m) (M : ℝ → State m), FlatPatch z M ∧ M (-4) = seed z V ∧
      Tendsto (fun y => (M y).1) (𝓝[<] (-2)) (𝓝 u)
  high : ∃ C > (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → C < ‖z‖ → ∀ V : Polar m,
    let M := seed z (V, 0)
    ‖z‖ * ‖V‖ + ‖M.2.2‖ ≤
      C * (‖M.1‖ + ‖z‖ * ‖M.1.1.1‖ + ‖z • M.1.2 + (4 : ℂ) • M.2.2‖)
  ignores : m = 0 → ∀ (z : ℂ) (V : Column m), seed z V = seed z (V.1, 0)
  gauge : m = 0 → ∀ (z : ℂ) (V : Column m) (g : SO),
    let M := seed z V
    let a := V.1.1.1 g
    let c := V.1.1.2.1 g
    M.1.1.1 g = -a + c / 4 ∧
    M.1.1.2.1 g = (z + 3) * c + 8 * z * a ∧
    M.2.1.1 g = c / 16 + z * a / 4 ∧
    M.2.1.2.1 g = -c + (z - 3) * z * a

class CenterAPI : Prop where
  seeds : ∀ m, ∃ seed, Seeds m seed

theorem atFrame_mem_island {y : ℝ} (hy : y < -2) (s : ℝ) (g : SO) :
    garden.atFrame (s, y) g ∈ island := by
  have neg : y < 0 := hy.trans (by norm_num)
  let a := Real.exp (-s)
  have ha : 0 < a := Real.exp_pos _
  change rad (sp (tx (a * (1 + 1 / y)) ((a / (-y)) • SO.ang g))) < a * (1 + 1 / y)
  rw [sp_tx, rad_smul, SO.rad_ang, abs_of_pos (div_pos ha (neg_pos.mpr neg)), mul_one,
    div_eq_mul_one_div a, mul_lt_mul_iff_right₀ ha, div_neg]
  have : -(1/2 : ℝ) < 1 / y := (lt_div_iff_of_neg neg).mpr (by linarith only [hy])
  linarith only [this]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris
