module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Ramp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RectificationTone
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Resonance interface: amplitudes, requests and readout

Paper II A.9. Cf. A.7 for our other scales. The principal amplitudes
of pressure: `As` for spinning primaries, `drive` for controllers (much
smaller). `jump` in mismatch units (relative to `As`) is slightly
bigger than the small divisor `delta`. We use interaction pulses of
width `C`, and inverse resonant response of width `X`, hence the ratio.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

/-- Spinning pressure unit. -/
def As : 𝓡 := A * cpowN (Ex.g / 2)

/-- Spinning amplitude with charge factor. -/
def amp (t : 𝓡) := As * Time.alphaStep t

def jump : 𝓡 := delta * X / C
def drive : 𝓡 := jump * (D / K) ^ 2

/-- The multiplier for the controller wave envelope (in addition to
the dimensionless chord and pulse). -/
def pref {r : FrequencyGraph} (i j : r.Idx) : 𝓡 :=
  drive / fixed (r.coupling i j)

/-! ## Startup factor -/

open Time
variable {t : 𝓡}

lemma cut_era (he : Era t) : t ≤ -(3 * emissionTimescale) :=
  he.upper.le.trans (by
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by norm_num) (by tfast)))

lemma slow_alpha (w : Width) : alpha.Rate 1 (fun _ => w.tRate) :=
  rate_alpha.mono (fun _ _ => (inv_pos.mpr norm_rise_pos).le)
    (fun _ _ => rise_rate.trans w.sig_le_tRate)

lemma alpha_off (ht : t ∈ timeTile.dom) (h : t ≤ -(2 * emissionTimescale)) : alpha t = 0 := by
  refine alpha_zero ht (h.trans ?_)
  rw [two_mul, neg_add_rev, sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le_neg (by tfast))

lemma alpha_wait (ht : t ∈ timeTile.dom) (he : t ≤ -(3 * emissionTimescale)) : alpha t = 0 :=
  alpha_off ht (he.trans (neg_le_neg
    (mul_le_mul_of_nonneg_right (by norm_num) (cpowN_pos _).le)))

/-!
## Resonant tuning request

Specify envelope functions for the non-spinning primary waves and for the
partners (as used for rectification and jet prescription, Paper II A.11).
The spinning primary waves grow their own profiles; we give an approximation
on the central strip, and much slower variation across the wings.
-/

/-- Primary requests (ignored on spinning trios); partner requests. -/
abbrev Score (r : FrequencyGraph) := (r.Idx → TrigonometricField slab) ×
    (r.Idx → TrigonometricField slab)

/-- Admissibility of a requested envelope. Gets multiplied by `A` and
by the activation factor `Time.alpha`. -/
structure Note (w : Width) (f : TrigonometricField slab) : Prop where
  t : TrigonometricField.Rate Frame.et (fun _ => w.tRate) f
  z : TrigonometricField.Rate Frame.ez (fun _ => ‖rho‖) f
  short : ∀ x ∈ slab.dom, f x ≠ 0 → ‖x.2‖ ≤ Real.exp (0.1 * Ex.x)
  size : ‖f‖ ≤ Real.exp (0.9 * Ex.g)

variable {r : FrequencyGraph}

structure Score.Valid (w : Width) (s : Score r) : Prop where
  main : ∀ i, Note w (s.1 i)
  aux : ∀ i, Note w (s.2 i)

/-- Full envelope of a label. -/
def env (p : Skt) (l : Label) : TrigonometricField slab := demod l (p l)

def err : ℝ := ‖A‖ * Real.exp (-0.1 * Ex.x)

/-- Pressure outcomes for a K-wave packet, stated with coarse slack. -/
structure Matches (s : Score r) (p : Skt) : Prop where
  main : ∀ i, ¬ r.Spin i → ∀ t ∈ timeTile.dom, ∀ z,
    ‖env p (r.primary i) (t, z) - (A : 𝓒) * Time.alpha t * s.1 i (t, z)‖ ≤ err
  aux : ∀ i, ∀ t ∈ timeTile.dom, ∀ z,
    ‖env p (r.partner i) (t, z) - (A : 𝓒) * Time.alpha t * s.2 i (t, z)‖ ≤ err
  rest : ∀ l, (∀ i, l ≠ r.primary i ∧ l ≠ -(r.primary i) ∧
    l ≠ r.partner i ∧ l ≠ -(r.partner i)) → ‖p l‖ ≤ err
  spin : ∀ i, r.Spin i → ∀ t ∈ timeTile.dom,
    ∀ z, ‖z‖ ≤ Real.exp (0.1 * Ex.x) →
    ‖env p (r.primary i) (t, z) -
      (A : 𝓒) * Time.alpha t * (cpowN (Ex.g / 2) : 𝓒)‖ ≤ err
  spin_size : ∀ i, r.Spin i → ‖p (r.primary i)‖ ≤ ‖A‖ * Real.exp (Ex.g / 2)
  spin_osc : ∀ i, r.Spin i → ∀ t ∈ timeTile.dom,
    ∀ z z', ‖z - z'‖ ≤ Real.exp (0.1 * Ex.x) →
    ‖env p (r.primary i) (t, z) - env p (r.primary i) (t, z')‖ ≤ err
  tail : ∀ l, ∀ t ∈ timeTile.dom, ∀ z, Real.exp (0.1 * Ex.b) < ‖z‖ →
    ‖p l (t, z)‖ ≤ ‖A‖ * Real.exp (-0.1 * Ex.d0)

/-!
## Interface for the spin calculation

To justify the spin estimates for the wake, we need some precise
information on how the resonant waves and their controllers were made.
Only needed for the narrow solution. Keep the dependency on this
information small via a predicate.
-/

/-- Property of a prescribed K pressure/wave-packet and K grating,
certifying that they come from our resonance tuning recipe (A.9
in Paper II). -/
class Certificate where
  Shining : Skt → Skt → Prop

export Certificate (Shining)

end HarmonicTransfer.ResonanceTuning

end

end OAI.MathematicalPhysics.NavierStokes
