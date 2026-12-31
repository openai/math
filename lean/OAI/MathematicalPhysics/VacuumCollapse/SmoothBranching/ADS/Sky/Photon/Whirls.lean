module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.ORoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Optical tests near the photon sphere

These are inputs for ruling out finite-affine ends in the photon ring.
Cf. ADS `zphoton` and `roptic`.

The field `g` here is the physical metric, in core units. Use Cartesian
compact-region coordinates, Boyer–Lindquist time with physical future
sign. Use polar coordinates only at high inclination.

* `World`: Schwarzschild comparison etc.
* `Moon`: localization to the narrow cone of the manuscript's direction
  tests N or D (here for *almost* null characteristics on a long interval).
* `Low`: approximate integral (absolute value close to axial momentum magnitude
  in transitions), with error
  beating its derivative cost.
* `High`: almost invariant normally hyperbolic graph with almost invariant
  action.

Unlike a possible stronger set of hypotheses, the last two only need
sufficiently long **windows** of control, with no periodicity requirements
and no exact invariance or homogeneity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped Matrix Matrix.Norms.Elementwise

abbrev Pt := V 4 × V 3
abbrev Field4 := V 4 → Mat 4 4

def H (g : Field4) (z : Pt) : ℝ := Ext.OpticK.rootR (g z.1) z.2

/-- Characteristic direction with temporal component one. -/
def flow (g : Field4) (z : Pt) : Pt :=
  let dH := fderiv ℝ (H g) z
  (tx 1 (fun i => dH (0, Pi.single i 1)),
   fun i => -dH (Pi.single i.succ 1, 0))

def Band : Set (V 4) :=
  {x | |rad (sp x) - 3| ≤ 0.1}

/-! ### Directional tests; formulas as for `Ext.Hall` -/

def R (s : ℝ) (x : V 4) : ℝ := (rad (sp x) - 3) / s

def pPhi (z : Pt) : ℝ := z.1 1 * z.2 1 - z.1 2 * z.2 0

def pitch (z : Pt) : ℝ := -(pPhi z) / (rad (sp z.1) * rad z.2)

def radial (z : Pt) : ℝ := (sp z.1 ⬝ᵥ z.2) / (rad (sp z.1) * rad z.2)

def signal (s : ℝ) (z : Pt) : ℝ :=
  max (|radial z| / s) (min |R s z.1 - pitch z| (max |R s z.1 - 1 / 200| (1 - |pitch z|)))

def Cone (s η : ℝ) (z : Pt) : Prop := z.2 ≠ 0 ∧ signal s z ≤ η

structure World (ε s : ℝ) (g : Field4) : Prop where
  symm {x : V 4} : x ∈ Band → (g x).IsSymm
  cd {x : V 4} : x ∈ Band → ContDiffAt ℝ 2 g x
  close {x : V 4} : x ∈ Band → ‖g x - Kerr.bl 0 x‖ ≤ ε
  bounded : ∃ B : ℝ, ∀ x ∈ Band, jnorm 1 g x ≤ B
  early {x : V 4} : x ∈ Band → R s x ≤ 0.0004 → Ax.StationaryAt g x
  far {x : V 4} : x ∈ Band → 0.09 ≤ R s x → R s x ≤ 2 →
    jnorm 2 (g - Kerr.bl 0) x ≤ ε

def Moon (s η : ℝ) (g : Field4) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ b : ℝ, 0 < b ∧ ∀ z : ℝ → Pt,
    (∀ t : ℝ, |t| ≤ T →
      (z t).1 ∈ Band ∧ (z t).2 ≠ 0 ∧
      ∃ v : Pt, HasDerivAt z v t ∧ v.1 0 = 1 ∧
        ‖v.1 - (flow g (z t)).1‖ ≤ b ∧
        ‖v.2 - (flow g (z t)).2‖ ≤ b * rad (z t).2) →
    Cone s η (z 0)

structure LowAt (s b A L : ℝ) (g : Field4) (Y : Pt → ℝ) (z : Pt) : Prop where
  diff : DifferentiableAt ℝ Y z
  lower : b⁻¹ ≤ |Y z|
  transition : R s z.1 ≤ 0.0005 ∨ 0.098 ≤ R s z.1 →
    abs (|Y z| - |pPhi z|) ≤ 0.0001
  cost : ‖fderiv ℝ Y z‖ ≤ A
  euler : |fderiv ℝ Y z (0, z.2) - Y z| ≤ (A * L)⁻¹
  drift : |fderiv ℝ Y z (flow g z)| ≤ (A * L)⁻¹

def Low (s η : ℝ) (g : Field4) : Prop :=
  ∃ b : ℝ, 1 ≤ b ∧ ∀ L : ℝ, 1 ≤ L → ∃ A : ℝ, 1 ≤ A ∧ ∃ Y : Pt → ℝ, ∀ z : Pt,
    Cone s η z → 0.0001 ≤ R s z.1 → R s z.1 ≤ 0.102 →
    |z.1 0| ≤ A * L → rad z.2 = 1 → LowAt s b A L g Y z

/-! ### High inclination in polar coordinates (t,φ,r,y) -/

def polar (g : Field4) : Field4 := fun x =>
  pull (g (Ax.polar x)) (Ax.polarJac x)

def J (z : Pt) : ℝ := Real.sqrt ((z.2 0 / Real.cos (z.1 3)) ^ 2 + z.2 2 ^ 2)

/-- Replace radius and radial momentum. -/
def over (z : Pt) (r p : ℝ) : Pt :=
  (vec4 (z.1 0) (z.1 1) r (z.1 3), vec3 (z.2 0) p (z.2 2))

def roundGraph (z : Pt) : V 3 := vec3 3 0 (J z)

/-- `G` gives radius, radial momentum, and action at given angular data.
Measured at radius 3, radial momentum zero, unit round action;
its derivative is tested on full phase directions. -/
structure HighAt (ε s L : ℝ) (g : Field4) (G : Pt → V 3) (z : Pt) : Prop where
  diff : DifferentiableAt ℝ G z
  position : 0.09 ≤ (G z 0 - 3) / s ∧ (G z 0 - 3) / s ≤ 2
  close : ‖G z - roundGraph z‖ ≤ ε
  first : ‖fderiv ℝ G z - fderiv ℝ roundGraph z‖ ≤ ε
  euler : ‖fderiv ℝ G z (0, z.2) - vec3 0 (G z 1) (G z 2)‖ ≤ L⁻¹
  drift :
    let v := flow (polar g) (over z (G z 0) (G z 1))
    ‖fderiv ℝ G z (over v 0 0) - vec3 (v.1 2) (v.2 1) 0‖ ≤ L⁻¹

def High (ε s : ℝ) (g : Field4) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∃ G : Pt → V 3, ∀ z : Pt,
    z.1 ∈ Ax.polarDom → z.1 2 = 3 → z.2 1 = 0 → J z = 1 →
    z.2 0 ≤ -0.097 → |z.1 0| ≤ L → |z.1 1| ≤ L → HighAt ε s L g G z

/-! ### Contract -/

structure Whirls (ε s η : ℝ) (g : Field4) : Prop where
  size : 0 < s ∧ s ≤ ε ∧ 0 < η ∧ η ≤ 1e-7
  world : World ε s g
  moon : Moon s η g
  low : Low s η g
  high : High ε s g

/-- Criteria for the pre-diagonal ring metric. -/
class WhirlsAPI [Request] [Design] [Block] [Ext.Cask] : Prop where
  whirls : ∀ ε : ℝ, 0 < ε → Ev (∃ s η : ℝ, Whirls ε s η Ext.Cask.g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Photon
