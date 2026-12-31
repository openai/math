module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Terminal signal algebra: definitions (Cm2–4)

A signal is represented in its spectral variable `q` (frequency measured in
units `1/h`). Its Fourier integral in the phase label `u` is called the *temporal*
representation. This label is not spacetime time.

To simplify linear algebra we extend integration to all functions
(`Micro.hintegral`). On actual signals and operations only ordinary integrals
occur.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff ComplexConjugate
open Micro (cis)

/-- Unbundled signal. -/
abbrev Spec1 := ℝ → ℂ

/-- Synthesis to temporal representation: `∫ cis (q*u/h) f(q) dq`. -/
def syn (h : ℝ) : Spec1 →ₗ[ℂ] Spec1 where
  toFun f u := Micro.hintegral volume ((fun q => cis (q*u/h)) * f)
  map_add' := by intros; ext; simp only [mul_add, map_add, Pi.add_apply]
  map_smul' := by intros; ext; simp only [mul_smul_comm, map_smul, RingHom.id_apply, Pi.smul_apply]

/-- Projection from temporal representation, normalization Cm2.2. -/
def proj (h : ℝ) : Spec1 →ₗ[ℂ] Spec1 where
  toFun a q := (2 * (Real.pi : ℂ) * h)⁻¹ *
    Micro.hintegral volume ((fun u => cis (-(q*u/h))) * a)
  map_add' := by intros; ext; simp only [mul_add, map_add, Pi.add_apply]
  map_smul' := by intros; ext; simp only [mul_smul_comm, map_smul, RingHom.id_apply, Pi.smul_apply]

attribute [irreducible] syn proj

/-- Ordinary convolution, kernel first: `∫ K(q-y)f(y) dy`. -/
def spread (K f : Spec1) : Spec1 :=
  fun q => ∫ y, K (q-y) * f y

/-- Scale a spectral convolution kernel. -/
def widen (μ : ℝ) (K : Spec1) : Spec1 := fun q => (μ : ℂ)⁻¹ * K (q/μ)

/-- Temporal multiplier with mask at aperture H. -/
def mask (h H : ℝ) (m : Spec1) : Spec1 →ₗ[ℂ] Spec1 :=
  proj h ∘ₗ LinearMap.mulLeft ℂ (fun u => m (u/H)) ∘ₗ syn h

/-- Detuning rule: temporal signal evaluated at `(1+d)u+ξ`. -/
def warp (h d ξ : ℝ) : Spec1 →ₗ[ℂ] Spec1 where
  toFun f q := (↑(1+d : ℝ) : ℂ)⁻¹ * cis (q/(1+d)*ξ/h) * f (q/(1+d))
  map_add' := by intros; ext; simp only [Pi.add_apply, mul_add]
  map_smul' := by intros; ext; simp only [Pi.smul_apply, RingHom.id_apply, mul_smul_comm]

theorem mask_apply (h H : ℝ) (m f : Spec1) :
    mask h H m f = proj h ((fun u => m (u/H)) * syn h f) := rfl

theorem warp_apply (h d ξ : ℝ) (f : Spec1) (q : ℝ) :
    warp h d ξ f q = (↑(1+d : ℝ) : ℂ)⁻¹ * cis (q/(1+d)*ξ/h) * f (q/(1+d)) := rfl

attribute [irreducible] mask warp

/-- Legal spectral representative. No a.e. quotient. -/
structure Rapid (f : Spec1) : Prop where
  meas : Measurable f
  decay (n : ℕ) : ∃ C, ∀ q, ‖f q‖ * (1+|q|)^n ≤ C

/-- A spectrum produced by a temporal signal smooth and supported in |u|≤L. -/
def Pulse (h L : ℝ) (f : Spec1) : Prop :=
  ∃ a : Spec1, ContDiff ℝ ∞ a ∧ (∀ u, L < |u| → a u = 0) ∧ proj h a = f

/-- Temporal cutoff of the lift Cm3.1 (at unit scale). -/
def win : Spec1 := fun v => Real.smoothTransition (4-v^2)

abbrev Mask := Spec1 × Spec1

/-- Mask of exterior order k, smooth also at infinity. -/
structure Fit (k : ℕ) (m : Mask) : Prop where
  smooth : ContDiff ℝ ∞ m.1
  smooth_out : ContDiff ℝ ∞ m.2
  match_eq (v : ℝ) (hv : v ≠ 0) : m.1 v = (↑(v⁻¹) : ℂ) ^ k * m.2 v⁻¹

def moment (n : ℕ) : Spec1 := fun v => (v : ℂ)^n * win v

/-- Scalar quartic on four slots with signs `++--`. -/
def quad (z : Fin 4 → ℂ) : ℂ := z 0 * z 1 * conj (z 2) * conj (z 3)

/-! ## Normal form of a wire instruction -/

/-- Numerical scales and detuning parameters of an instruction. -/
structure Frame where
  /-- Wavelength on the wire. -/
  h : ℝ
  /-- Input wavelength (usually the same). -/
  hIn : ℝ
  /-- Aperture of final mask train. -/
  H : ℝ
  /-- Apertures of the four inputs. -/
  HIn : Fin 4 → ℝ
  /-- Frequency unit in polynomial corrections. -/
  span : ℝ
  d : ℝ
  ξ : ℝ

abbrev Powers := (Fin 4 → ℕ) × ℕ

def deg (p : Powers) : ℕ := (∑ i, p.1 i) + p.2

def powers (N : ℕ) : Finset Powers :=
  let s := Finset.range (N+1)
  ((Fintype.piFinset fun _ => s) ×ˢ s).filter fun p => deg p ≤ N

@[simp] theorem mem_powers {N : ℕ} {p : Powers} : p ∈ powers N ↔ deg p ≤ N := by
  simp only [powers, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨And.right, fun hp => ⟨⟨fun i => ?_, ?_⟩, hp⟩⟩
  · have : p.1 i ≤ ∑ j, p.1 j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold deg at hp
    omega
  · unfold deg at hp
    omega

namespace Frame

def X (F : Frame) : Spec1 := fun q => ↑((q-1)/F.span)

def pulse (F : Frame) (p : Powers) (f : Fin 4 → Spec1) : Spec1 :=
  warp F.h F.d F.ξ (F.X ^ p.2 * fun q =>
    quad fun i => mask F.hIn (F.HIn i) (moment (p.1 i)) (f i) q)

/-- Single term of the normal form. A sum over powers and input/output components
describes the full instruction (Cm4); the coefficients `m` may depend on the field. -/
def term (F : Frame) (p : Powers) (m : Mask) (f : Fin 4 → Spec1) : Spec1 :=
  mask F.h F.H m.1 (F.pulse p f)

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
