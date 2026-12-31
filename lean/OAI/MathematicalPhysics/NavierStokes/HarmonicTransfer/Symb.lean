module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph.LineGraph
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Tuned dispersion data

Response at a fixed temporal and angular frequency. `gamma` here is a
bank's moment multiplier normalized as a contribution to mismatch,
before the radial feedback. The full linear multiplier `symb`
includes both banks, the radial feedback and the vacuum impedance.

We tune for a high-order zero softened at width X⁻¹ (Paper II A9).
Here we soften with a power of a quadratic. We synchronize a common
pulse profile (normalized Fourier transform `hat`) with the wing of
this multiplier so that applying the inverse produces a transformed
pulse close to the simple model `model`, even through derivatives.

`ξ` denotes axial frequency; `q` denotes offset from the carrier.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Label

/-!
## Support bands of the K population

They cover a neighborhood of each grating frequency (for the auxiliary
gratings used in narrow mode). Conversely, the supports are confined to
slightly enlarged detuning intervals. In particular outer (spinning)
bands are confined inside the synchronization regions.
-/

class KBands [Scale] [Capacity] [KPop] : Prop where
  floor {l : Label} (h : ∃ j, l = trios.aux j ∨ l = -(trios.aux j)) {p : 𝓡}
      (hp : ‖ω l / p - k l‖ ≤ ‖rho‖) :
      ‖K‖⁻¹ ^ 2 / ‖D‖ ^ 100 ≤ ‖popK .core p‖
  core {p : 𝓡} (hp : popK .core p ≠ 0) :
    ∃ j, ‖ω (trios.aux j) / p - k (trios.aux j)‖ ≤ ‖Y‖⁻¹
  spin {p : 𝓡} (hp : popK .spin p ≠ 0) :
    ∃ i, trios.Spin i ∧ |C * (ω (trios.primary i) / p - k (trios.primary i))| ≤ 1

namespace Dispersion

/-! ## Regions around the carrier -/

def margin : ℝ := Real.exp (Ex.kd / 2)

lemma one_lt_margin : 1 < margin := by tfast
lemma margin_pos : 0 < margin := by tfast

variable [Scale]

/-- Broad region of definition/estimates for the symbol around the carrier. -/
def band (l : Label) : Set 𝓡 :=
  {ξ | ‖ξ - TL.k0 (tl l)‖ ≤ margin}

/-- Finer region in *offset* frequencies (`C*q` bounded on norm level). -/
def zone : Set 𝓡 := {q | ‖q‖ ≤ ‖rho‖}

def scale (q : 𝓡) : ℝ := max ‖X‖⁻¹ ‖q‖

/-- Local scale for jet bounds. Inverse `X` or distance to carrier, whichever's larger. -/
def dirs (q : 𝓡) : Set 𝓡 := {v | ‖v‖ ≤ scale q}

section
variable {q r ξ : 𝓡} {l : Label}

lemma scale_pos (q : 𝓡) : 0 < scale q :=
  lt_of_lt_of_le (by tfast : 0 < ‖X‖⁻¹) (le_max_left ..)

lemma mem_zone : q ∈ zone ↔ ‖C*q‖ ≤ 1 := by
  change ‖q‖ ≤ ‖rho‖ ↔ _
  rw [show ‖rho‖ = 1 / ‖C‖ by tfast, le_div_iff₀' (by tfast), norm_mul]

lemma zone_margin (h : q ∈ zone) : ‖q‖ ≤ margin :=
  le_trans h (by tfast)

lemma scale_zone (h : q ∈ zone) : scale q ≤ ‖rho‖ :=
  max_le (by tfast) h

lemma dirs_zone (h : q ∈ zone) : dirs q ⊆ zone :=
  fun _ hr => le_trans hr (scale_zone h)

lemma neg_zone : -q ∈ zone ↔ q ∈ zone := by simp [zone]

lemma k_offset (l) : ‖k l - TL.k0 (tl l)‖ ≤ 1 := by
  change ‖TL.k0 (tl l) + fixed (Label.h l) - TL.k0 (tl l)‖ ≤ 1
  rw [add_sub_cancel_left]
  exact norm_fixed_le _

lemma band_k : ξ ∈ band l ↔ ‖ξ - k l‖ ≤ margin := by
  have h := (k_offset l).trans one_lt_margin.le
  exact ⟨fun e => um_trans' e h, fun e => um_trans e h⟩

lemma band_k_add : k l + q ∈ band l ↔ ‖q‖ ≤ margin := by rw [band_k, add_sub_cancel_left]

lemma band_neg : -ξ ∈ band (-l) ↔ ξ ∈ band l := by
  rw [band_k, band_k, map_neg, neg_sub_neg, norm_sub_rev]

lemma band_tl {l'} (e : tl l = tl l') : band l = band l' := by rw [band, band, e]

lemma band_omega (h : ξ ∈ band l) : ‖ξ - ω l‖ ≤ ‖D‖ :=
  um_trans ((band_k.mp h).trans (by tfast)) (norm_k_sub_ω_le _)

lemma band_norm (hl : isK l) (h : ξ ∈ band l) : ‖ξ‖ = ‖K‖ :=
  um_eq hl.norm_ω ((band_omega h).trans_lt (by tfast))

lemma scale_le (hr : ‖r - q‖ ≤ scale q) : scale r ≤ scale q :=
  max_le (le_max_left ..) (um_pass hr (le_max_right ..))

lemma nearby_zone (h : q ∈ zone) (hr : ‖r - q‖ ≤ scale q) : r ∈ zone :=
  dirs_zone h ((le_max_right ..).trans (scale_le hr))

lemma zone_open : IsOpen zone := um_box_isOpen (by tfast)

lemma band_clopen (l) : IsClopen (band l) :=
  clopen_of_stable margin_pos fun _ _ h h' => um_trans h'.le h

end

/-! ## Symbol law -/

def loadFactor (ξ : 𝓡) : 𝓡 := -(cpowN (-Ex.e) * (ξ/K)^2)

variable [Capacity]

/-- Dispersion data. See module documentation for the symbols. -/
class Data where
  gamma : Bank → Label → 𝓡 → 𝓒
  symb : Label → 𝓡 → 𝓒
  hat : trios.Idx → 𝓡 → 𝓒
  d : ℕ
  height : trios.Idx → 𝓡
  breadth : trios.Idx → 𝓡

export Data (gamma symb hat d height breadth)

variable [Data]

def n : ℕ := 2 * d

/-- Reciprocal envelope of the Lorentzian profile. -/
def decay (q : 𝓡) : ℝ := (max 1 ‖X*q‖)^n

/-- Target shape in frequency space for the bound wave. -/
def model (i : trios.Idx) (q : 𝓡) : 𝓡 :=
  height i / (breadth i ^ 2 + (X*q)^2)^d

def crit (i : trios.Idx) (q : 𝓡) : 𝓒 :=
  symb (trios.primary i) (k (trios.primary i) + q)

/-- Spectrum of the bound wave, with frequency multiplier divided by the symbol
(and with the overall factor `X` removed). Used in the narrow zone. -/
def sync (i : trios.Idx) (q : 𝓡) : 𝓒 :=
  trios.diag i * hat i q * (delta / crit i q)

/-- On a spinning index: model and pulse; estimate of the softened denominator;
synchronization — accuracy of the frequency profile even in the wings. -/
structure Shape (i : trios.Idx) : Prop where
  breadth_pos : 0 < breadth i
  norm_breadth : ‖breadth i‖ = 1
  mass : X * intervalIntegral (-(breadth i*emissionTimescale/X))
    (breadth i*emissionTimescale/X) (model i) = fixed (2*Real.pi)
  norm_model (q : 𝓡) : ‖model i q‖ = (decay q)⁻¹
  regular_model : Regular (model i)
  jet_model (q : 𝓡) : JetBound (dirs q) (model i) q (decay q)⁻¹
  regular_hat : Regular (hat i)
  jet_hat (q : 𝓡) : JetBound zone (hat i) q 1
  hat_zero : hat i 0 = 1
  short_hat {q : 𝓡} : q ∉ zone → hat i q = 0
  norm_crit {q : 𝓡} : q ∈ zone → ‖crit i q‖ = ‖delta‖ * decay q
  reg_crit : RegularOn (crit i) zone
  jet_crit {q : 𝓡} : q ∈ zone → JetBound (dirs q) (crit i) q ‖crit i q‖
  cre_crit {q : 𝓡} : q ∈ zone → - (1/100 : 𝓡) ≤ cre (crit i q)
  error (q : 𝓡) : |C*q| ≤ 3 →
    ‖sync i q - model i q‖ ≤ ‖C*q‖ * ‖FrequencyGraph.breaker‖ / decay q
  jet_error (q : 𝓡) : |C*q| ≤ 3 →
    JetBound (dirs q) (fun v => sync i v - model i v) q (‖FrequencyGraph.breaker‖ / decay q)
  unit_far {q : 𝓡} (h : q ∉ zone) : ‖q‖ ≤ margin → ‖crit i q‖ = 1

/-- Symbol estimates on every K-line band. The tuned zero is softened, occurring
only on the selected lines. Nonresonant labels miss it on narrow bands. -/
structure Bounds (l : Label) : Prop where
  forward_jet {ξ} : ξ ∈ band l → JetBound zone (symb l) ξ 1
  reg : RegularOn (symb l) (band l)
  lower {ξ} : ξ ∈ band l → ‖delta‖ ≤ ‖symb l ξ‖
  jet {ξ} : ξ ∈ band l →
    JetBound {v | ‖v‖ ≤ ‖X‖⁻¹} (symb l) ξ ‖symb l ξ‖
  regular {ξ} : ξ ∈ band l → ¬trios.Critical l → ‖symb l ξ‖ = 1
  unselected {ξ} : ξ ∈ band l → ¬trios.Selected l → ‖K‖⁻¹ ^ 2 ≤ ‖symb l ξ‖
  narrow {ξ} : ‖ξ - k l‖ ≤ ‖rho‖ → ¬trios.Resonant l → ‖symb l ξ‖ = 1
  gamma_bound (s : Bank) {ξ} : ξ ∈ band l → ‖gamma s l ξ‖ ≤ 1
  outer_approx {ξ} : ξ ∈ band l →
    ‖symb l ξ - (fixed (|a l|⁻¹) : 𝓡) - gamma .spin l ξ‖ ≤ ‖D‖⁻¹ ^ 10
  neutral (h : charge l = 0) {ξ} : ξ ∈ band l → ‖gamma .spin l ξ‖ ≤ ‖D‖⁻¹ ^ 2

/-- Properties achieved by tuning. The dispersion symbol itself is specified by
`Response` elsewhere (once the populations are in scope). -/
class Law : Prop where
  bounds {l} (hl : isK l) : Bounds l
  shape {i} (hi : trios.Spin i) : Shape i
  symb_neg {l} (hl : isK l) (ξ) : symb (-l) (-ξ) = star (symb l ξ)
  same {l l'} (hl : isK l) : tl l = tl l' → |m l| = |m l'| → symb l = symb l'
  star_hat {i j} (h : trios.Adj i j) (q) : star (hat i q) = hat j (-q)
  degree : 2 ≤ d
  decay_one (q : 𝓡) : 1 ≤ decay q
  decay_le {q : 𝓡} : q ∈ zone → decay q ≤ ‖delta‖⁻¹

end Dispersion
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
