module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Frozen spectral data

See [V] D2.1, D0.3, C8.5.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate

/-- A scalar jet probe. -/
structure JetProbe where
  w : List (Fin 4)
  i : Fin 4
  j : Fin 4

/-- Probe a field at offset `b` from `x`, in units of the local wavelength.
Here `h` denotes an order-one field (has already been multiplied by N). -/
def JetProbe.read (p : JetProbe) (n : ℝ) (h : X 4 → Mat 4) (x b : X 4) : ℝ :=
  (len x / n) ^ p.w.length * pds p.w h (x + (len x / n) • b) p.i p.j

/-- Invariance under an echo of the field. -/
lemma JetProbe.read_echo {d : ℝ} (hd : 0 < d) {f : X 4 → Mat 4}
    (hf : (fun y => f (d • y)) = f) (p : JetProbe) (n : ℝ) (x b : X 4) :
    p.read n f (d • x) b = p.read n f x b := /-impl-/ by
  have hpds := pds_comp_smul p.w f d
  rw [hf] at hpds
  rw [JetProbe.read, JetProbe.read, len_smul, abs_of_pos hd, mul_div_assoc,
    mul_pow, mul_smul, ← smul_add]
  conv_rhs => rw [hpds]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Read on a plane wave in the same units. -/
def JetProbe.plane (p : JetProbe) (k : X 4) (pol : Mat 4) (b : X 4) : ℂ :=
  Torus.wave k b * (p.w.map (fun i => Complex.I * k i)).prod * pol p.i p.j

abbrev Polar := Fin 3 × Fin 3

/-- At each event, circular spectral mixture at the local wavelength scale.
Intended (away from zero): `k x ξ` is the future null covector with spatial part `ξ`.
`pol` gives polarizations (Parseval frame index), `d` is spectral density. -/
structure Spectrum where
  k : X 4 → X 3 → X 4
  pol : X 4 → X 3 → Polar → Mat 4
  d : X 4 → X 3 → ℝ

namespace Spectrum

def mode (s : Spectrum) (x : X 4) (ξ : X 3) (a : Polar) (p : JetProbe) (b : X 4) : ℂ :=
  p.plane (s.k x ξ) (s.pol x ξ a) b

/-- Covariance of Gaussian plane jets. Normalization as for unit circular noise,
using each mode plus conjugate. This is the formal second moment; we work
directly with the moments, without realizing the continuum Gaussian process. -/
def cov (s : Spectrum) (x : X 4) (p : JetProbe) (b : X 4) (q : JetProbe) (c : X 4) : ℝ :=
  ∑ a : Polar, ∫ ξ, s.d x ξ * (2 * (s.mode x ξ a p b * conj (s.mode x ξ a q c)).re)

/-- In the regularity predicate, frequency support and upper derivative bounds
allow subpowers. A lower bound at a frequency is separate (`Bright`). -/
structure Regular (N : Scale) (s : ℋ Spectrum) : Prop where
  d_nonneg : Ev (∀ x ≠ 0, ∀ ξ, 0 ≤ s.d x ξ)
  d_hard : ∀ x : ℋ (X 4), Ev (x ≠ 0) → ∀ ξ : ℋ (X 3), Ev (s.d x ξ ≠ 0) → N.Mag 0 ξ
  d_sym : ∀ x : ℋ (X 4), Ev (x ≠ 0) → ∀ ξ : ℋ (X 3),
    N.g.Sym ⊤ (Function.uncurry s.d) (x, ξ)
      (Sum.elim (fun _ => (len x)⁻¹) (fun _ => 1)) 1
  k_time : Ev (∀ x ≠ 0, ∀ ξ ≠ 0, X.tail (s.k x ξ) = ξ)
  k_sym : ∀ x : ℋ (X 4), Ev (x ≠ 0) → ∀ ξ : ℋ (X 3), N.Mag 0 ξ →
    N.g.Sym ⊤ (Function.uncurry s.k) (x, ξ)
      (Sum.elim (fun _ => (len x)⁻¹) (fun _ => 1)) 1
  pol_sym : ∀ x : ℋ (X 4), Ev (x ≠ 0) → ∀ ξ : ℋ (X 3), N.Mag 0 ξ →
    N.g.Sym ⊤ (Function.uncurry s.pol) (x, ξ)
      (Sum.elim (fun _ => (len x)⁻¹) (fun _ => 1)) 1

/-- At one frequency, a lower bound (in modulus) with inverse-subpower margin.
Used off origin with regular spectra, so this gives positive density. -/
def Bright (N : Scale) (s : ℋ Spectrum) (x : ℋ (X 4)) : Prop :=
  ∃ ξ : ℋ (X 3), N.Lo 0 (s.d x ξ)

end Spectrum

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
