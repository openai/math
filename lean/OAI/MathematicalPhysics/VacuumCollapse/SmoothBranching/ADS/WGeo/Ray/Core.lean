module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Null rays: phase space and Hamiltonian flow

We use compact metrics on the doubled cylinder and **fixed cylinder time sections**
(ADS). A spatial covector is expressed in the global
right-invariant frame. For calculus on the spatial phase space we use an ambient
presentation, extending trivially in the radial coordinate of the position quaternion.
The Hamiltonian is signed: the positive sign corresponds to the future ray with
the given spatial covector (or increasing Past time when using reversed metrics).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-- Compact covariant metric, in the frame of `ESU.frame`. -/
abbrev Metric := ESU → Mat 4 4

def empty : Metric := fun _ => ESU.eta

abbrev Point := S3 × V 3
abbrev Space := V 4 × V 3

open Classical in
def unit (x : V 4) : S3 := if hx : x = 0 then 1 else ⟨dir x, rad_eq_one.mp (rad_dir hx)⟩

lemma unit_val {x : V 4} (hx : x ≠ 0) : (unit x).1 = dir x := by simp [unit, hx]

@[simp] lemma unit_of_sphere (x : S3) : unit x.1 = x := by
  have hu := rad_eq_one.mpr x.2
  have hx : x.1 ≠ 0 := rad_eq_zero.not.mp (hu.symm ▸ one_ne_zero)
  exact Subtype.ext ((unit_val hx).trans (dir_eq hu))

def pack (p : Point) : Space := (p.1.1, p.2)
def unpack (p : Space) : Point := (unit p.1, p.2)

@[simp] lemma unpack_pack (p : Point) : unpack (pack p) = p := Prod.ext (unit_of_sphere p.1) rfl

/-- Ambient lift, normalizing the spatial coordinate. -/
def lift {E : Type*} (f : ESU → E) (x : ℝ × V 4) : E :=
  f (x.1, unit x.2)

/-- Right frame, homogeneous extension. -/
def frame (q : V 4) (v : V 3) : V 4 := mulQ (packQ v 0) q

/-- Right coframe (imaginary part of `w/q`). -/
def coframe (q w : V 4) : V 3 := (q ⬝ᵥ q)⁻¹ • imQ (mulQ w (conjQ q))

/-- Tautological form. -/
def taut (p v : Space) : ℝ := p.2 ⬝ᵥ coframe p.1 v.1

/-- Exterior derivative of `taut` (for nonzero q). -/
def dtaut (p v w : Space) : ℝ :=
  let a := coframe p.1 v.1
  let b := coframe p.1 w.1
  v.2 ⬝ᵥ b - w.2 ⬝ᵥ a + 2 * (p.2 ⬝ᵥ cross3 a b)

def gradQ (H : Space → ℝ) (p : Space) : V 3 :=
  fun i => fderiv ℝ H p (frame p.1 (Pi.single i 1), 0)

def gradP (H : Space → ℝ) (p : Space) : V 3 :=
  fun i => fderiv ℝ H p (0, Pi.single i 1)

/-- Hamiltonian vector field with no radial component.
For degree zero extension in the position-radius variable,
`dtaut p (vector H p) v = -fderiv ℝ H p v`. -/
def vector (H : Space → ℝ) (p : Space) : Space :=
  let v := gradP H p
  (frame p.1 v, (2 : ℝ) • cross3 v p.2 - gradQ H p)

/-- Signed ray Hamiltonian. -/
def Ham (g : Metric) (s : Sense) (t : ℝ) (p : Point) : ℝ :=
  s.val * hroot (g (t,p.1)) s p.2

def field (g : Metric) (s : Sense) (t : ℝ) : Space → Space :=
  vector (Ham g s t ∘ unpack)

def valid : Set Space := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

theorem valid_open : IsOpen valid :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

theorem pack_valid {p : Point} (hp : p.2 ≠ 0) : pack p ∈ valid := by
  refine ⟨rad_eq_zero.not.mp ?_, hp⟩
  change rad p.1.1 ≠ 0
  rw [rad_eq_one.mpr p.1.2]
  exact one_ne_zero

def evolution (g : Metric) (s : Sense) : Evolution Space :=
  let v := Function.uncurry (field g s)
  ode {x | x.2 ∈ valid ∧ ContDiffAt ℝ 1 v x} v

/-- Section map from time `t₀` to time `t₁`. Used with nonzero momentum. -/
def flow (g : Metric) (s : Sense) (t₀ t₁ : ℝ) (p : Point) : Point :=
  unpack ((evolution g s).flow t₀ (pack p) t₁)

/-- Flow lifted to ambient space, output position on the unit sphere. -/
def liftFlow (g : Metric) (s : Sense) (t₀ t₁ : ℝ) : Space → Space :=
  pack ∘ flow g s t₀ t₁ ∘ unpack

/-! ## Regularity for global ray flow -/

/-- Timelike time covector; inverse metric positive definite on spatial covectors. -/
structure RootReg (G : Mat 4 4) : Prop where
  symm : Gᵀ = G
  det_ne : G.det ≠ 0
  timelike : G⁻¹ 0 0 < 0
  pos (ξ : V 3) : ξ ≠ 0 → 0 < vecT 0 ξ ⬝ᵥ (G⁻¹ *ᵥ vecT 0 ξ)

/-- Global regularity assumption. -/
structure Good (g : Metric) : Prop where
  reg (x : ESU) : RootReg (g x)
  cd (x : ℝ × V 4) : x.2 ≠ 0 → ContDiffAt ℝ 2 (lift g) x

structure CloseSmooth (g : Hy Metric) : Prop where
  smooth : Ev (∀ x : ℝ × V 4, x.2 ≠ 0 → ContDiffAt ℝ ∞ (lift g) x)
  small (k : ℕ) (ε : ℝ) : 0 < ε →
    Ev (∀ x : ℝ × V 4, 1/2 ≤ rad x.2 → rad x.2 ≤ 2 →
       ‖iteratedFDeriv ℝ k (lift g - lift empty) x‖ < ε)

/-- Piecewise smooth metric very close to empty; e.g., for
short-leg estimates of the long flows in the reversal. -/
structure Close (g : Hy Metric) : Prop where
  good : Ev (Good g)
  north : ∃ f : Hy Metric, CloseSmooth f ∧ Ev (∀ x : ESU, 0 ≤ ESU.z x → g x = f x)
  south : ∃ f : Hy Metric, CloseSmooth f ∧ Ev (∀ x : ESU, ESU.z x ≤ 0 → g x = f x)

/-! ## Optical test on rays (ADS) -/

/-- Variation of minus the signed Hamiltonian, at fixed spatial covector. -/
def readRoot (G : Mat 4 4) (s : Sense) (ξ : V 3)
    (J : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  let v := G⁻¹ *ᵥ rootCov G s ξ
  let w : Fin 4 → ℂ := fun i => v i
  (w ⬝ᵥ (J *ᵥ w)) / (2 * w 0)

/-- Windowed optical reading on the positive ray from section zero,
with actual local momentum. -/
def opWin (g : Metric) (w : ℝ → ℝ) (J : ESU → Matrix (Fin 4) (Fin 4) ℂ)
    (t : ℝ) (n : S2) : ℂ :=
  ∫ t' : ℝ, (w (t' - t)) •
    let p := flow g .pos 0 t' (1, n.1)
    readRoot (g (t',p.1)) .pos p.2 (J (t',p.1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray
