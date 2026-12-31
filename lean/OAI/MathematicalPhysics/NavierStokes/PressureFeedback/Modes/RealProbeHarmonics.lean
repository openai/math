module

public import OAI.Analysis.AsymptoticField.Periodic
public import Mathlib.Analysis.Normed.Operator.Mul
import OAI.Analysis.AsymptoticField.Scalar
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Real probe harmonics

Write a real signal of a single angular frequency in terms of
its complex amplitude. Normalized as if writing Fourier terms:
we take twice the real part, corresponding to summing a term
and its conjugate.

We use this for the amplified writing wave. Here are the basic
calculus rules. In particular we will need the average of a
product of two such signals, hence the frequency decomposition
in `mul_harmonic`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Modes

open Analysis.AsymptoticField
open scoped FastCol
variable [Scale]

/-- Real probe harmonic (with factor two), as a linear function of
the complex amplitude. In cycle coordinates (so for an integer mode the period is 1). -/
def harmonic (m x : 𝓡) : 𝓒 →L[𝓡] 𝓡 :=
  (2 : 𝓡) • cre.comp (ContinuousLinearMap.mul 𝓡 𝓒 (cchar 1 m x))

theorem harmonic_apply (m x) (v) :
    harmonic m x v = 2 * cre (cchar 1 m x * v) := rfl

section harmonic
variable (m x : 𝓡)

theorem norm_harmonic_le (v : 𝓒) :
    ‖harmonic m x v‖ ≤ ‖v‖ := by
  rw [harmonic_apply, norm_mul, norm_ofNat_col, one_mul]
  simpa only [norm_mul, norm_cchar, one_mul] using norm_cre_le (cchar 1 m x * v)

theorem harmonic_coe (v : 𝓒) :
    (harmonic m x v : 𝓒) = cchar 1 m x * v + cchar 1 (-m) x * star v := by
  rw [harmonic_apply, ← star_cchar, ← star_mul', map_mul, map_ofNat, two_cre]

theorem harmonic_half (a : 𝓒) :
    harmonic m x ((2 : 𝓡)⁻¹ • a) = cre (cchar 1 m x * a) := by
  rw [map_smul, harmonic_apply, smul_eq_mul, inv_mul_cancel_left₀ (by norm_num)]

end harmonic

theorem niOn_harmonic (m : 𝓡) (v : 𝓒) {s : Set 𝓡} :
    NearlyInternalOn (fun x => harmonic m x v) s :=
  (NearlyInternalOn.const _).mul
    (((NearlyInternalOn.const m).cchar 1 NearlyInternalOn.id).mul (NearlyInternalOn.const v)).cre

theorem hasDerivAt_harmonic (m : 𝓡) (v : 𝓒) (x : 𝓡) :
    HasDerivAt (fun z => harmonic m z v) (harmonic m x (cfreq 1 m * v)) x := by
  rw [harmonic_apply, ← mul_assoc, mul_comm (cchar ..) (cfreq ..)]
  exact (cre.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_cchar 1 m x).mul_const v)).const_mul 2

/-- A nonzero mode has zero average. -/
theorem intervalIntegral_harmonic_zero {m : 𝓡} (hm : m ∈ cInt) (hn : m ≠ 0) (v : 𝓒) :
    intervalIntegral 0 1 (fun z => harmonic m z v) = 0 := by
  let L : 𝓒 →L[𝓡] 𝓡 :=
    (2 : 𝓡) • cre.comp ((ContinuousLinearMap.mul 𝓡 𝓒).flip v)
  have a := pcf_cchar (P := 1) one_ne_zero hm (zero_mem _)
  rw [pcf_zero, inv_one, one_smul, ite_eq_right (Ne.symm hn)] at a
  exact (intervalIntegral_clm ((NearlyInternalOn.const m).cchar 1 NearlyInternalOn.id) L).trans
    (by rw [a, map_zero])

/-- Frequency doubling and the constant component in a product. -/
theorem mul_harmonic (m x : 𝓡) (v w : 𝓒) :
    harmonic m x v * harmonic m x w =
      harmonic (m + m) x (v * w) + 2 * cre (v * star w) := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, harmonic_coe, add_mul,
    map_add]
  simp only [harmonic_apply, cchar_add_left, cchar_neg_left]
  simp only [mul_assoc, mul_inv_cancel_left₀ (cchar_ne_zero 1 m x),
    mul_comm v w, mul_comm v (star w)]

/-- A shift giving a quarter cycle (for mode other than zero). -/
def quarterWave (m : 𝓡) := (4 * m)⁻¹

theorem turnQuarter {m} (h : m ≠ 0) : cchar 1 m (quarterWave m) = cI := by
  rw [cchar, quarterWave, show _ / 1 * _ = fixed (Real.pi / 2) from by
    rw [fixed_div, fixed_ofNat]; change _ = cpi / 2; field_simp; ring,
    wave_fixed]
  simp [cI]

end PressureFeedback.Modes

end

end OAI.MathematicalPhysics.NavierStokes
