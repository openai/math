module

public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Point
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Plane coordinates and area calculus for the meridian construction

On the plane (`R × R`), we use the area form `wedge`, Jacobian
`jac`, Hamiltonian velocity `ham` for a stream function (turn sense
counterclockwise for convex radial stream), and adjugate
`jacAdj` of a change of coordinates. After these tools over
general normed fields come the basic coordinates over Col.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace HarmonicTransfer.Meridian

open scoped FastNormed

/-! ## Area calculus -/

section Calculus

variable {R : Type*}

section
variable [CommRing R]

def wedge (x y : R × R) := x.1 * y.2 - x.2 * y.1

variable (x y z : R × R) (c : R)

theorem wedge_comm : wedge x y = -wedge y x := by unfold wedge; ring

@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]

@[simp] theorem wedge_add_left : wedge (x + y) z = wedge x z + wedge y z := by
  simp [wedge]; ring

@[simp] theorem wedge_add_right : wedge x (y + z) = wedge x y + wedge x z := by
  simp [wedge]; ring

@[simp] theorem wedge_smul_left : wedge (c • x) y = c * wedge x y := by
  simp [wedge]; ring

@[simp] theorem wedge_smul_right : wedge x (c • y) = c * wedge x y := by
  simp [wedge]; ring

/-- Expansion in a frame, scaled by its area. -/
theorem wedge_coords : wedge z y • x + wedge x z • y = wedge x y • z := by
  ext <;> simp [wedge] <;> ring

theorem plane_split : x = x.1 • ((1, 0) : R × R) + x.2 • (0, 1) := by ext <;> simp

end

variable [NontriviallyNormedField R] {x : R × R}

def jac (f : R × R → R × R) (x : R × R) :=
  wedge (fderiv R f x (1, 0)) (fderiv R f x (0, 1))

def div2 (f : R × R → R × R) (x : R × R) :=
  (fderiv R f x (1, 0)).1 + (fderiv R f x (0, 1)).2

/-- Adjugate of the Jacobian matrix applied to `v`. -/
def jacAdj (f : R × R → R × R) (x v : R × R) : R × R :=
  (wedge v (fderiv R f x (0, 1)), wedge (fderiv R f x (1, 0)) v)

/-- Hamiltonian vector field. -/
def ham (H : R × R → R) (x : R × R) : R × R :=
  (-fderiv R H x (0, 1), fderiv R H x (1, 0))

/-! ### Area scaling -/

theorem plane_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace R E]
    (L : R × R →L[R] E) (v) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  conv_lhs => rw [plane_split v]
  rw [map_add, map_smul, map_smul]

variable {f g : R × R → R × R} {H G : R × R → R}

theorem wedge_fderiv (f : R × R → R × R) (x u v) :
    wedge (fderiv R f x u) (fderiv R f x v) = jac f x * wedge u v := by
  rw [plane_apply _ u, plane_apply _ v]
  simp [jac, wedge]
  ring

theorem div2_wedge (f : R × R → R × R) (x u v) :
    div2 f x * wedge u v = wedge (fderiv R f x u) v + wedge u (fderiv R f x v) := by
  rw [plane_apply _ u, plane_apply _ v]
  simp [div2, wedge]
  ring

theorem jac_congr (e : f =ᶠ[𝓝 x] g) : jac f x = jac g x := by simp [jac, e.fderiv_eq]

theorem jac_comp (hg : DifferentiableAt R g (f x)) (hf : DifferentiableAt R f x) :
    jac (fun y => g (f y)) x = jac g (f x) * jac f x := by
  conv_lhs => rw [jac, fderiv_fun_comp x hg hf]
  exact wedge_fderiv ..

@[simp] theorem jac_id (x : R × R) : jac (fun y => y) x = 1 := by simp [jac, wedge]

theorem jac_smul (c : R) (x : R × R) : jac (fun y => c • y) x = c ^ 2 := by
  rw [jac, fderiv_fun_const_smul (f := fun y => y) differentiableAt_id]
  simp [wedge, sq]

/-! ### Adjugate and Cramer's rule -/

lemma jacAdj_congr {v}
    (e : f =ᶠ[𝓝 x] g) : jacAdj f x v = jacAdj g x v := by
  simp [jacAdj, e.fderiv_eq]

@[simp] lemma jacAdj_zero (f : R × R → R × R) (x) : jacAdj f x 0 = 0 := by
  ext <;> simp [jacAdj, wedge]

@[simp] lemma jacAdj_id (x v : R × R) : jacAdj (fun y => y) x v = v := by
  simp [jacAdj, wedge]

theorem push_jacAdj (f : R × R → R × R) (x v) :
    fderiv R f x (jacAdj f x v) = jac f x • v := by
  rw [plane_apply]
  exact wedge_coords ..

/-- RHS is also `jacAdj f x (fderiv R f x v)`. -/
theorem jac_split (f : R × R → R × R) (x v) :
    jac f x • v =
      (wedge (fderiv R f x v) (fderiv R f x (0, 1)),
       wedge (fderiv R f x (1, 0)) (fderiv R f x v)) := by
  rw [wedge_fderiv, wedge_fderiv]
  ext <;> simp [wedge]

theorem bijective_of_jac (h : jac f x ≠ 0) :
    Function.Bijective (fderiv R f x) := by
  constructor
  · intro u v e
    apply smul_right_injective _ h
    change jac f x • u = jac f x • v
    rw [jac_split, jac_split, e]
  · intro v
    exact ⟨jacAdj f x ((jac f x)⁻¹ • v), by rw [push_jacAdj, smul_inv_smul₀ h]⟩

/-- Recognizing the adjugate action by pullback. -/
theorem eq_jacAdj {u v} (h : ∀ d, wedge d u = wedge (fderiv R f x d) v) :
    u = jacAdj f x v := by
  rw [jacAdj, wedge_comm, ← h, ← h]
  simp [wedge]

/-! ### Hamiltonians -/

theorem ham_congr (e : H =ᶠ[𝓝 x] G) : ham H x = ham G x := by simp [ham, e.fderiv_eq]

theorem ham_add (hH : DifferentiableAt R H x) (hG : DifferentiableAt R G x) :
    ham (fun y => H y + G y) x = ham H x + ham G x := by
  simp [ham, fderiv_fun_add hH hG, add_comm]

theorem wedge_ham (H : R × R → R) (x v) : wedge v (ham H x) = fderiv R H x v := by
  rw [plane_apply _ v]
  simp [wedge, ham]

/-- Transformation of Hamiltonian vector fields (no nondegeneracy required). -/
theorem ham_pull (hH : DifferentiableAt R H (f x)) (hf : DifferentiableAt R f x) :
    fderiv R f x (ham (fun y => H (f y)) x) = jac f x • ham H (f x) := by
  rw [← push_jacAdj]
  exact congrArg _ (eq_jacAdj fun d => by
    rw [wedge_ham, wedge_ham, fderiv_fun_comp x hH hf]; rfl)

theorem ham_mul_const (hH : DifferentiableAt R H x) (c : R) :
    ham (fun y => H y * c) x = c • ham H x := by
  rw [ham, fderiv_mul_const hH]
  ext <;> simp [ham]

theorem ham_div_const (hH : DifferentiableAt R H x) (c : R) :
    ham (fun y => H y / c) x = c⁻¹ • ham H x := by
  simp_rw [div_eq_mul_inv]; exact ham_mul_const hH _

theorem ham_pull_div (hH : DifferentiableAt R H (f x)) (hf : DifferentiableAt R f x)
    {c : R} (hj : jac f x = c) (hne : c ≠ 0) :
    fderiv R f x (ham (fun y => H (f y) / c) x) = ham H (f x) := by
  have h : DifferentiableAt R (fun y => H (f y)) x := hH.comp x hf
  rw [ham_div_const h, map_smul, ham_pull hH hf, hj, inv_smul_smul₀ hne]

/-! ### A derivative rule -/

theorem hasDerivAt_wedge {t : R} {f g : R → R × R} {u v}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => wedge (f s) (g s)) (wedge u (g t) + wedge (f t) v) t := by
  have fst {f : R → R × R} {u} (h : HasDerivAt f u t) : HasDerivAt (fun s => (f s).1) u.1 t :=
    (ContinuousLinearMap.fst R R R).hasFDerivAt.comp_hasDerivAt t h
  have snd {f : R → R × R} {u} (h : HasDerivAt f u t) : HasDerivAt (fun s => (f s).2) u.2 t :=
    (ContinuousLinearMap.snd R R R).hasFDerivAt.comp_hasDerivAt t h
  rw [show wedge u (g t) + wedge (f t) v =
    (u.1 * (g t).2 + (f t).1 * v.2) - (u.2 * (g t).1 + (f t).2 * v.1) by unfold wedge; ring]
  exact ((fst hf).mul (snd hg)).sub ((snd hf).mul (fst hg))

end Calculus

/-! ## Plane coordinates

Angles are in turns; positive direction counterclockwise. -/

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale]

abbrev Plane := 𝓡 × 𝓡

def rsq (x : Plane) := x.1 ^ 2 + x.2 ^ 2

def rad (x : Plane) := csqrt (rsq x)

def disk : Set Plane := {x | rsq x ≤ 1}

def dot (x y : Plane) := x.1 * y.1 + x.2 * y.2

def perp (x : Plane) : Plane := (-x.2, x.1)

def cmul (x y : Plane) : Plane :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def mirror (x : Plane) : Plane := (x.1, -x.2)

def circ (t : 𝓡) : Plane := (ccos (2 * cpi * t), csin (2 * cpi * t))

def rot (t : 𝓡) : Plane → Plane := cmul (circ t)

/-- Initial round loop. -/
def roundShort (r s : 𝓡) : Plane := (1, 1) + r • circ (-s)

theorem norm_wedge_le (x y : Plane) : ‖wedge x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold wedge
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg, norm_mul, norm_mul, Prod.norm_def, Prod.norm_def]
  apply max_le <;> gcongr <;> simp

end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
