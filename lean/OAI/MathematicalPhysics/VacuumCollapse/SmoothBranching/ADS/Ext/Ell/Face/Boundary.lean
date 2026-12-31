module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Kerr.ExteriorEllKerr
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields

/-!
# Schwarzschild linear boundary operator

Round screen; cf. ADS. Used in the proof of
the stationary inverse. Working over the reals, the scalar conformal
factor unknown is eliminated. In work rows we use invertibly recombined
equations: mean curvature variation, integrated time-time and time-axial
umbilicity variations.

For the square solver we append four columns modifying gauge data, and
four tests of the normal-tangential trace. Both use the time/rotation fields.
For uniformity we use the same format for covector Dirichlet problems,
omitting unused data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ax Chart
open scoped Matrix ContDiff

/-- In the tensor problem: lapse adjustment, rotation adjustment, gauge columns. -/
abbrev Aux := ℝ × ℝ × V 4

/-- Trace data in boundary equations; the components are

* Dirichlet or kinematic row,
* mean curvature row,
* gauge row,
* scalar rows. -/
abbrev Door (k : Rank) :=
  (S2 → k.R) × (S2 → ℝ) × (S2 → V 4) × Aux

/-! ### Tangential apparatus -/

def radV (n : S2) : V 4 := tx 0 n.1

def pt (n : S2) : V 4 := tx 0 ((3:ℝ) • n.1)

def tang (n : S2) : Mat 4 4 := 1 - Matrix.vecMulVec (radV n) (radV n)

def cut (n : S2) (h : Mat 4 4) : Mat 4 4 := tang n * h * tang n

/-- Induced metric and inverse (only tangential slots). -/
def gam (n : S2) : Mat 4 4 := tang n - (4/3:ℝ) • Matrix.vecMulVec dt dt

def gamUp (n : S2) : Mat 4 4 := tang n - (4:ℝ) • Matrix.vecMulVec dt dt

def tr (n : S2) (h : Mat 4 4) : ℝ := EE.pair (gamUp n) h

def tf (n : S2) (h : Mat 4 4) : Mat 4 4 := cut n h - (tr n h / 3) • gam n

def adjust (n : S2) (l v : ℝ) : Mat 4 4 :=
  let z := (-l/3) • dt + v • axis (pt n)
  Matrix.vecMulVec dt z + Matrix.vecMulVec z dt

def kin (h : V 4 → Mat 4 4) (l v : ℝ) (n : S2) : Mat 4 4 :=
  tf n (h (pt n) - adjust n l v)

/-! ### Gauge and tests -/

def B (h : V 4 → Mat 4 4) (x : V 4) : V 4 :=
  let g := Kerr.bl 0 x
  let dΓ := EE.Spot.linChrist (Kerr.bl 0) h x
  g *ᵥ (fun i => EE.pair g⁻¹ (Matrix.of (dΓ i)))

def kill (v x : V 4) : V 4 := tx (v 0) (cross3 (sp v) (sp x))

def post (v : V 4) (n : S2) : V 4 := gam n *ᵥ kill v (pt n)

def dial (h : V 4 → Mat 4 4) (i : Fin 4) : ℝ :=
  ∫ n, radV n ⬝ᵥ (h (pt n) *ᵥ kill (Pi.single i 1) (pt n)) ∂area2

/-! ### Work -/

/-- Linearization of umbilicity, for fixed normal curvature, times
the length of the outward conormal `-dr`. Its tangential trace is
the corresponding linearization of mean curvature. -/
def bend (h : V 4 → Mat 4 4) (n : S2) : Mat 4 4 :=
  let a := radV n
  let H := h (pt n)
  let dΓ := EE.Spot.linChrist (Kerr.bl 0) h (pt n)
  cut n ((∑ i, a i • Matrix.of (dΓ i)) +
    (1/9:ℝ) • (H - ((a ⬝ᵥ (H *ᵥ a))/6) • gam n))

def workL (h : V 4 → Mat 4 4) : ℝ :=
  ∫ n, bend h n 0 0 ∂area2

def workV (h : V 4 → Mat 4 4) : ℝ :=
  ∫ n, (bend h n *ᵥ axis (pt n)) 0 ∂area2

/-! ### Operator -/

def bc : (k : Rank) → (V 4 → k.R) → Aux → Door k
  | .v, u, a => (fun n => u (pt n), 0, 0, a)
  | .m, h, (l,v,c) =>
    (kin h l v, fun n => tr n (bend h n), fun n => B h (pt n) - post c n,
      workL h, workV h, dial h)

/-! ### Data -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Smooth (u : S2 → E) : Prop :=
  ∀ n : S2, ContDiffAt ℝ ∞ (u ∘ sph.toSph) n.1

def NormLE (j : ℕ) (α C : ℝ) (u : S2 → E) : Prop :=
  ∀ i ≤ j,
    let d := iteratedFDeriv ℝ i (u ∘ sph.toSph)
    ∀ n : S2, ‖d n.1‖ ≤ C ∧ ∀ m : S2, ‖d n.1 - d m.1‖ ≤ C * ‖n.1 - m.1‖ ^ α

end

def parityM : Mat 4 4 := Matrix.diagonal (vec4 1 (-1) (-1) (-1))

def Plausible : (k : Rank) → Door k → Prop
  | .v, (f,r,y,_) =>
    (∀ n, f (-n) = parityM *ᵥ f n) ∧ r = 0 ∧ y = 0
  | .m, (f,r,y,_) =>
    (∀ n, f (-n) = parityM * f n * parityM) ∧
    (∀ n, (f n).IsSymm ∧ tf n (f n) = f n) ∧
    (∀ n, r (-n) = r n) ∧ (∀ n, y (-n) = parityM *ᵥ y n)

def OK (k : Rank) (d : Door k) : Prop :=
  Smooth d.1 ∧ Smooth d.2.1 ∧ Smooth d.2.2.1 ∧ Plausible k d

def Bound (k : Rank) (α C : ℝ) (d : Door k) : Prop :=
  NormLE 2 α C d.1 ∧ NormLE 1 α C d.2.1 ∧ NormLE 1 α C d.2.2.1 ∧ ‖d.2.2.2‖ ≤ C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face
