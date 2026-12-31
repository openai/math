module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Uniqueness from characteristic data

Systems arising in the News proof. All in the ordinary closed cone, with
metric `g` making the boundary characteristic.  Uses a stress current,
with a singular weight to account for singular transport at the vertex.
The form equations are specified in Cartesian coordinates and use only
principal derivatives; all bounded lower-order terms may be included in
the remainder estimates (local big-O by all unknowns).

Systems:

* Scalar or vector wave equation, homogeneous of first order in the field.
* Coupled form system in degrees 1,2,3 (Cartan normality errors).
* Maxwell + radial transport (parallel scale and radial gauge comparison).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Conormal to the cone. -/
def nu (z : V 4) : V 4 := tx (z 0) (-sp z)

/-- Barrier in the region `K`. -/
structure Cut (K : Set (V 4)) (g : V 4 → Mat 4 4) (c : V 4 → ℝ) : Prop where
  cd : ContDiff ℝ 1 c
  nonneg : ∀ x, 0 ≤ c x
  compact : HasCompactSupport c
  safe : cone ∩ tsupport c ⊆ K
  causal : ∀ x ∈ K, ∀ v, bil (g x) v v ≤ 0 → 0 ≤ v 0 → fderiv ℝ c x v ≤ 0
  radial : ∀ x ∈ K, fderiv ℝ c x x ≤ 0

structure EnergyBase (K : Set (V 4)) (g : V 4 → Mat 4 4) : Prop where
  sub : K ⊆ cone
  frame : ∃ θ : V 4 → Mat 4 4, ∀ x ∈ K,
    ContDiffAt ℝ 1 θ x ∧ (θ x).det ≠ 0 ∧ g x = pull (eta 4) (θ x)
  time : ∀ x ∈ K, (g x)⁻¹ 0 0 < 0
  char : ∀ x ∈ K, rad (sp x) = x 0 → bil (g x)⁻¹ (nu x) (nu x) = 0

namespace Forms

abbrev Form0 (ι : Type) := ι → ℝ
abbrev Form1 (ι : Type) := Fin 4 → Form0 ι
abbrev Form2 (ι : Type) := Fin 4 → Form1 ι
abbrev Form3 (ι : Type) := Fin 4 → Form2 ι

variable {ι : Type}

def alt2 (f : Form2 ι) : Prop := ∀ i j, f i j = -f j i
def alt3 (m : Form3 ι) : Prop := (∀ i j, m i j = -m j i) ∧ ∀ i, alt2 (m i)

variable [Fintype ι]

def d1 (l : V 4 → Form1 ι) (x : V 4) : Form2 ι :=
  fun i j => pd i l x j - pd j l x i

def d2 (f : V 4 → Form2 ι) (x : V 4) : Form3 ι :=
  fun i j k => pd i f x j k + pd j f x k i + pd k f x i j

def d3 (m : V 4 → Form3 ι) (x : V 4) : Fin 4 → Form3 ι :=
  fun i j k l =>
    pd i m x j k l - pd j m x i k l + pd k m x i j l - pd l m x i j k

def div1 (g : V 4 → Mat 4 4) (l : V 4 → Form1 ι) (x : V 4) : Form0 ι :=
  ∑ i, ∑ j, (g x)⁻¹ i j • pd i l x j

def div2 (g : V 4 → Mat 4 4) (f : V 4 → Form2 ι) (x : V 4) : Form1 ι :=
  ∑ i, ∑ j, (g x)⁻¹ i j • pd i f x j

def div3 (g : V 4 → Mat 4 4) (m : V 4 → Form3 ι) (x : V 4) : Form2 ι :=
  ∑ i, ∑ j, (g x)⁻¹ i j • pd i m x j

end Forms

open Forms

/-- Wave as a first-order system; zero boundary data required only for the scalar. -/
structure WaveBounds {ι : Type} [Fintype ι]
    (K : Set (V 4)) (g : V 4 → Mat 4 4)
    (u : V 4 → Form0 ι) (p : V 4 → Form1 ι) : Prop where
  du : ∀ x ∈ K, DifferentiableAt ℝ u x
  dp : ∀ x ∈ K, DifferentiableAt ℝ p x
  boundary : ∀ x ∈ K, rad (sp x) = x 0 → u x = 0
  grad : ∀ x ∈ K, ∀ i, (fun y => pd i u y - p y i) =O[𝓝[K] x] u
  curl : ∀ x ∈ K, d1 p =O[𝓝[K] x] (fun y => (u y, p y))
  div : ∀ x ∈ K, div1 g p =O[𝓝[K] x] (fun y => (u y, p y))

/-- Coupled system: Maxwell plus odd form with Dirac equation. -/
structure FormBounds {ι : Type} [Fintype ι]
    (K : Set (V 4)) (g : V 4 → Mat 4 4)
    (f : V 4 → Form2 ι) (l : V 4 → Form1 ι) (m : V 4 → Form3 ι) : Prop where
  df : ∀ x ∈ K, DifferentiableAt ℝ f x
  dl : ∀ x ∈ K, DifferentiableAt ℝ l x
  dm : ∀ x ∈ K, DifferentiableAt ℝ m x
  boundary : ∀ x ∈ K, rad (sp x) = x 0 → f x = 0 ∧ l x = 0 ∧ m x = 0
  af : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, alt2 (f y)
  am : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, alt3 (m y)
  curlF : ∀ x ∈ K, d2 f =O[𝓝[K] x] (fun y => (f y, l y, m y))
  divF : ∀ x ∈ K, div2 g f =O[𝓝[K] x] (fun y => (f y, l y, m y))
  divL : ∀ x ∈ K, div1 g l =O[𝓝[K] x] (fun y => (f y, l y, m y))
  curlM : ∀ x ∈ K, d3 m =O[𝓝[K] x] (fun y => (f y, l y, m y))
  divM : ∀ x ∈ K, (fun y => div3 g m y - d1 l y) =O[𝓝[K] x] (fun y => (f y, l y, m y))

/-- Maxwell + radial transport. No boundary data required on transport unknown. -/
structure RadialBounds {ι : Type} [Fintype ι]
    (K : Set (V 4)) (g : V 4 → Mat 4 4)
    (f : V 4 → Form2 ι) (a : V 4 → Form1 ι) : Prop where
  df : ∀ x ∈ K, DifferentiableAt ℝ f x
  da : ∀ x ∈ K, DifferentiableAt ℝ a x
  boundary : ∀ x ∈ K, rad (sp x) = x 0 → f x = 0
  af : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, alt2 (f y)
  curl : ∀ x ∈ K, d2 f =O[𝓝[K] x] (fun y => (f y, a y))
  div : ∀ x ∈ K, div2 g f =O[𝓝[K] x] (fun y => (f y, a y))
  transport : ∀ x ∈ K, (fun y => a y + fderiv ℝ a y y) =O[𝓝[K] x]
    (fun y => ‖y‖ • (f y, a y))

class EnergyAPI : Prop where
  wave : ∀ {K g c}, EnergyBase K g → Cut K g c →
    ∀ {ι : Type} [Fintype ι] {u : V 4 → Form0 ι} {p : V 4 → Form1 ι},
      WaveBounds K g u p →
      ∀ x ∈ K, 0 < c x → u x = 0 ∧ p x = 0
  forms : ∀ {K g c}, EnergyBase K g → Cut K g c →
    ∀ {ι : Type} [Fintype ι] {f : V 4 → Form2 ι} {l : V 4 → Form1 ι} {m : V 4 → Form3 ι},
      FormBounds K g f l m →
      ∀ x ∈ K, 0 < c x → f x = 0 ∧ l x = 0 ∧ m x = 0
  radial : ∀ {K g c}, EnergyBase K g → Cut K g c →
    ∀ {ι : Type} [Fintype ι] {f : V 4 → Form2 ι} {a : V 4 → Form1 ι},
      RadialBounds K g f a →
      ∀ x ∈ K, 0 < c x → f x = 0 ∧ a x = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
