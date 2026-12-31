module

public import OAI.Analysis.AsymptoticField.CauchyTransform.BoundaryValue
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symb
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Building blocks for the K populations

## Normalization of model profiles

We normalize with a finite integral taken over [-T, T]. The model is
the negative power of a quadratic. We choose its breadth depending
on the line, to get the right mass. The high even order `orderN`
is chosen just once to set the scale ratio `X/C`.
-/

open OAI.Analysis.AsymptoticField.CauchyTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Dispersion.Fit

open Analysis.AsymptoticField Set

section
variable [Capacity]

/-- Spinner's leading unsigned temporal frequency coefficient (not the phase speed). -/
def speed (i : trios.Idx) : ℝ := |TL.a (trios.line i)|
def factor (i : trios.Idx) : ℝ := if i.2 = 0 then 2 else 1

lemma speed_pos (i : trios.Idx) : 0 < speed i :=
  zero_lt_one.trans (trios.abs_a i).1

lemma fs_pos (i : trios.Idx) : 0 < factor i * speed i :=
  mul_pos (by unfold factor; split <;> norm_num) (speed_pos i)

end

section
variable [Scale]

/-- Set the spectral tail exponent to realize the prescribed scale ratio. -/
class Degree where
  halfN : ℕ
  lower : 2 ≤ halfN
  ratio : (C/X)^(2*halfN) = delta

export Degree (halfN)

lemma degree : Nonempty Degree :=
  ⟨⟨1425000000000000000000000, by decide, by tfast⟩⟩

variable [Degree]

def orderN := 2 * halfN

def quad (s u : 𝓡) := (s^2 + u^2)^halfN

lemma regular_quad (s) : Regular (quad s) :=
  ((RegularOn.const _).add (RegularOn.id.pow _)).pow _

lemma quad_pos {s} (hs : 0 < s) (u) : 0 < quad s u := by unfold quad; positivity

lemma norm_quad (s u) : ‖quad s u‖ = max ‖s‖ ‖u‖ ^ orderN := by
  rw [quad, norm_pow, norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _),
    norm_pow, norm_pow, orderN, pow_mul]
  exact congrArg (· ^ halfN) (pow_left_monotoneOn.map_max (norm_nonneg _) (norm_nonneg _)).symm

lemma quad_mul (t s u) : quad (t*s) (t*u) = t^orderN * quad s u := by
  rw [quad, quad, mul_pow, mul_pow, ← mul_add, mul_pow, orderN, pow_mul]

lemma jet_quad {s r u} (hs : ‖s‖ ≤ r) (hu : ‖u‖ ≤ r) :
    JetBound {v | ‖v‖ ≤ r} (quad s) u (r^orderN) := by
  rw [orderN, pow_mul]
  apply JetBound.pow
  exact ((JetBound.const _).add ((JetBound.id_box hu).pow 2)).mono
    (max_le (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs _) le_rfl)

lemma quad_error {s u} (hs : ‖s‖ ≤ 1) (hu : ‖u‖ ≤ 1) : ‖quad s u - u^orderN‖ ≤ ‖s‖ := by
  have H := ((regular_quad u).mono (subset_univ _)).lip_on_unit_ball
    (fun _ hv => (jet_quad hu hv).mono (one_pow _).le)
    (norm_zero.trans_le zero_le_one) hs
  rw [quad, quad, zero_pow (by decide), add_zero, add_comm (u^2), sub_zero] at H
  rw [orderN, pow_mul]
  exact H

def lorentz (u : 𝓡) := (quad 1 u)⁻¹
def total : 𝓡 := intervalIntegral (-emissionTimescale) emissionTimescale lorentz / fixed (2*Real.pi)

lemma regular_lorentz : Regular lorentz :=
  (regular_quad 1).inv (fun _ _ => (quad_pos zero_lt_one _).ne')

lemma norm_lorentz (u) : ‖lorentz u‖ = ((max 1 ‖u‖)^orderN)⁻¹ := by
  rw [lorentz, norm_inv, norm_quad, norm_one]

lemma orderN_lower : 4 ≤ orderN := Nat.mul_le_mul_left 2 Degree.lower

lemma norm_total : ‖total‖ = 1 := by
  have hi {s} : NearlyInternalOn lorentz s := regular_lorentz.ni.mono (subset_univ _)
  rw [total, norm_div, norm_fixed (by positivity), div_one]
  refine le_antisymm (norm_intervalIntegral_le_of_center hi 0 (fun x _ => ?_)) ?_
  · rw [sub_zero, norm_lorentz, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact (le_max_right ..).trans (le_self_pow₀ (le_max_left ..) (by have := orderN_lower; omega))
  have h := hi.norm_intervalIntegral_rect (fun _ _ => (inv_pos.mpr (quad_pos zero_lt_one _)).le)
    (neg_nonpos.mpr
      (by tfast : 0 ≤ emissionTimescale)) zero_le_one (by tfast : 1 ≤ emissionTimescale) (C := 1) (fun x hx => by
      rw [norm_lorentz, max_eq_left ((norm_mono hx.1 hx.2).trans_eq norm_one), one_pow, inv_one])
  simpa only [sub_zero, norm_one, one_mul] using h

variable [Capacity]

def radius (i : trios.Idx) : 𝓡 :=
  fixed ((factor i * speed i)^(((orderN - 1 : ℕ) : ℝ)⁻¹))
def heightAt (i : trios.Idx) : 𝓡 :=
  fixed (factor i * speed i) / total

/-- To be `Dispersion.model`. Radius calibrated so the profile has unit normalized mass. -/
def profile (i : trios.Idx) (q : 𝓡) : 𝓡 :=
  heightAt i / quad (radius i) (X*q)

lemma radius_pos (i : trios.Idx) : 0 < radius i :=
  fixed_pos_iff.mpr (Real.rpow_pos_of_pos (fs_pos i) _)

lemma norm_radius (i : trios.Idx) : ‖radius i‖ = 1 :=
  norm_fixed (Real.rpow_pos_of_pos (fs_pos i) _).ne'

lemma norm_heightAt (i : trios.Idx) : ‖heightAt i‖ = 1 := by
  rw [heightAt, norm_div, norm_total, norm_fixed (fs_pos i).ne', div_one]

lemma radius_pow (i : trios.Idx) :
    radius i ^ orderN = radius i * fixed (factor i * speed i) := by
  have h := orderN_lower
  conv_lhs => arg 2; rw [show orderN = orderN - 1 + 1 by omega]
  rw [pow_succ', radius]
  congr 1
  exact (map_pow fixedHom _ _).symm.trans
    (congrArg _ (Real.rpow_inv_natCast_pow (fs_pos i).le (by omega)))

lemma regular_profile (i : trios.Idx) : Regular (profile i) :=
  (RegularOn.const _).div ((regular_quad _).after ((RegularOn.const _).mul .id))
    (fun _ _ => (quad_pos (radius_pos _) _).ne')

lemma norm_profile (i : trios.Idx) (q : 𝓡) :
    ‖profile i q‖ = ((max 1 ‖X*q‖)^orderN)⁻¹ := by
  rw [profile, norm_div, norm_heightAt, norm_quad, norm_radius, one_div]

omit [Capacity] [Degree] in
lemma scale_norm (q : 𝓡) : ‖X‖ * scale q = max 1 ‖X*q‖ := by
  rw [scale, mul_max_of_nonneg _ _ (norm_nonneg _), mul_inv_cancel₀ (by tfast), norm_mul]

lemma jet_profile (i : trios.Idx) (q : 𝓡) :
    JetBound (dirs q) (profile i) q ((max 1 ‖X*q‖)^orderN)⁻¹ := by
  have x : JetBound (dirs q) (fun u => X*u) q (max 1 ‖X*q‖) := by
    rw [← scale_norm]
    exact (JetBound.const X).mul (JetBound.id_box (le_max_right ..))
  have a := (jet_quad (by rw [norm_radius]; exact le_max_left ..) (le_max_right ..)
    (s := radius i)).comp_ball x
  nth_rw 1 [← one_div, ← norm_heightAt i]
  exact (JetBound.const _).div a (quad_pos (radius_pos _) _).ne' (by rw [norm_quad, norm_radius])

lemma mass_profile (i : trios.Idx) :
    X * intervalIntegral (-(radius i*emissionTimescale/X))
      (radius i*emissionTimescale/X) (profile i) = fixed (2*Real.pi) := by
  have xr : X ≠ 0 := by tfast
  have fn : (fun u => profile i (u * (radius i / X))) =
      (fun u => (radius i * total)⁻¹ • lorentz u) := by
    funext u
    have ne := (fixed_pos_iff.mpr (fs_pos i)).ne'
    have h := quad_mul (radius i) 1 u
    rw [mul_one, radius_pow] at h
    rw [profile, heightAt, smul_eq_mul, lorentz, mul_left_comm X, mul_div_cancel₀ _ xr, mul_comm u, h]
    field_simp
  have hi := intervalIntegral_affine (c := 0) (d := radius i / X)
    (a := -emissionTimescale) (b := emissionTimescale)
    ((regular_profile i).ni.mono (subset_univ _))
  simp only [zero_add, neg_mul, smul_eq_mul] at hi
  rw [fn, intervalIntegral_smul (regular_lorentz.ni.mono (subset_univ _)), smul_eq_mul] at hi
  rw [mul_comm (radius i) emissionTimescale, mul_div_assoc, ← hi,
    ← mul_assoc, mul_div_cancel₀ _ xr, ← mul_assoc]
  have hmass : intervalIntegral (-emissionTimescale) emissionTimescale lorentz =
    total * fixed (2*Real.pi) :=
    (div_mul_cancel₀ _ (fixed_pos_iff.mpr (by positivity)).ne').symm
  rw [hmass, ← mul_assoc]
  have hne := norm_ne_zero_iff.mp (norm_total.trans_ne one_ne_zero)
  have := radius_pos i
  field_simp

end

/-!
## Local profile palette for dispersion

At each spun line we will install a speed band, using a nonnegative profile
in the affine reciprocal-speed coordinate. Choose a family of profiles:
their density-response jets can be set, and at baseline the dispersion
has a flat critical point, with an off-point and harmonic noncollision
condition. Record the normalized leading shape `wing` (a Taylor quotient).
-/

section
variable [Scale] [Degree]

/-- Local parameters for speed profile selection (TX response jet). -/
abbrev Keys := Fin (orderN + 1) → 𝓒

def unitBall : Set 𝓡 := {v | ‖v‖ ≤ 1}

def leading : 𝓒 := total • (-cI)
def home : Keys := TargetResponse orderN leading

/-- Selectable speed profile and baseline (`home`) wing. -/
class Palette where
  bump : Keys → 𝓡 → 𝓡
  pin : PrescribedResponse bump leading
  wing : 𝓡 → 𝓒
  regular_wing : Regular wing
  jet_wing (u : 𝓡) : JetBound unitBall wing u 1
  wing_zero : wing 0 = 1
  expansion (u : 𝓡) :
    1 + densityResponse (bump home) u = u^orderN • (leading * wing u)

export Palette (bump pin wing regular_wing jet_wing wing_zero expansion)

lemma norm_leading : ‖leading‖ = 1 := by
  rw [leading, norm_smul, norm_neg, norm_cI, norm_total, one_mul]

lemma leading_ne : leading ≠ 0 :=
  norm_ne_zero_iff.mp (norm_leading.trans_ne one_ne_zero)

lemma home_le : ‖home‖ ≤ 1 := TargetResponse_le _ norm_leading

variable [Palette]

lemma wing_le (u) : ‖wing u‖ ≤ 1 := (jet_wing u).norm

lemma wing_close {u} (hu : ‖u‖ ≤ 1) : ‖wing u - 1‖ ≤ ‖u‖ := by
  simpa only [sub_zero, wing_zero] using
    (regular_wing.mono (subset_univ _)).lip_on_unit_ball (fun _ _ => jet_wing _)
      (show ‖(0 : 𝓡)‖ ≤ 1 by simp) hu

lemma norm_wing {u} (hu : ‖u‖ ≤ 1) : ‖wing u‖ = 1 := by
  rcases hu.eq_or_lt with e | e
  · have h := pin.bounds.off e
    rwa [← home, expansion, norm_smul, norm_pow, norm_mul, e, norm_leading,
      one_pow, one_mul, one_mul] at h
  · exact um_eq_one ((wing_close hu).trans_lt e)

end

/-!
## Population from individually sourced speed bands

For each spinning line, place a band of speeds about its phase speed.
We describe it directly by a localized profile in a rescaled reciprocal
speed, to prescribe the density response jets efficiently. The bands are
nonnegative; the population inherits relative derivative estimates.
In the inner group we place smaller auxiliary bands to power the grating.
Here we work at arbitrary settings of the profiles within unit bounds.
-/

open Label Filter Classical
open scoped Topology

variable [Capacity]

/-- Profile slots in the spin/core banks; plus `extra` (blanket),
not included in the frozen dispersion. -/
inductive Slot where
  | wave (i : trios.Yoke)
  | helper (j : trios.Aux)
  | extra

def pool : Bank → Finset Slot
  | .spin => (finite_range Slot.wave).toFinset
  | .core => (finite_range Slot.helper).toFinset

lemma spin_pool {j} : j ∈ pool .spin ↔ ∃ i, Slot.wave i = j :=
  Set.Finite.mem_toFinset _
lemma core_pool {j} : j ∈ pool .core ↔ ∃ i, Slot.helper i = j :=
  Set.Finite.mem_toFinset _

/-- Oriented primary; flip at leaves. -/
def entry (i : trios.Idx) : Label :=
  if i.2 = 0 then trios.primary i else -(trios.primary i)

lemma entryK (i : trios.Idx) : isK (entry i) := by
  unfold entry
  split <;> simpa using (trios.active_primary i).isK

lemma helperK (j : trios.Aux) : isK (trios.aux j) := (trios.active_aux j).isK

variable [Scale]

def center : Slot → 𝓡
  | .wave i => k (entry i) / ω (entry i)
  | .helper j => k (trios.aux j) / ω (trios.aux j)
  | .extra => 1

def stretch : Slot → 𝓡
  | .wave i => C * ω (entry i)
  | .helper j => Y * ω (trios.aux j)
  | .extra => K / D ^ 2

def weight (i : trios.Idx) : 𝓡 := fixed ((speed i)⁻¹)

def strength : Slot → 𝓡
  | .wave i => weight i
  | .helper _ => (D ^ 50)⁻¹
  | .extra => (D ^ 102)⁻¹

def amp (j : Slot) : 𝓡 := strength j / (K * |stretch j|)

/-- Affine coordinate in reciprocal speed. -/
def knob (j : Slot) (p : 𝓡) : 𝓡 := stretch j * (p⁻¹ - center j)

section
variable [Degree]

abbrev Setting := trios.Yoke → Keys

def turn (σ : Setting) : Slot → Keys
  | .wave i => σ i
  | .helper _ => home
  | .extra => home

variable [Palette]

/-- Population contribution of a slot. -/
def lane (σ : Setting) (j : Slot) (p : 𝓡) : 𝓡 :=
  amp j * bump (turn σ j) (knob j p)

def density (σ : Setting) (r : Finset Slot) (p : 𝓡) : 𝓡 :=
  ∑ j ∈ r, lane σ j p

abbrev pop (σ : Setting) : KPop :=
  ⟨fun s => density σ (pool s), density σ {.extra}⟩

end

lemma norm_weight (i : trios.Idx) : ‖weight i‖ = 1 :=
  norm_fixed (inv_ne_zero (speed_pos i).ne')

omit [Capacity] in
lemma omega_ne {l} (hl : isK l) : ω l ≠ 0 :=
  ω_eq_zero.not.mpr hl.not_low

lemma center_sub_one (j : Slot) : ‖center j - 1‖ ≤ ‖D‖ / ‖K‖ := by
  have h {l} (hl : isK l) : ‖k l / ω l - 1‖ ≤ ‖D‖ / ‖K‖ := by
    rw [div_sub_one (omega_ne hl), norm_div, hl.norm_ω]
    exact div_le_div_of_nonneg_right hl.norm_k_sub_ω_le (norm_nonneg _)
  cases j with
  | wave i => exact h (entryK i)
  | helper a => exact h (helperK a)
  | extra => rw [center, sub_self, norm_zero]; tfast

lemma center_norm (j : Slot) : ‖center j‖ = 1 := by trop [center_sub_one j]

lemma strength_le (j : Slot) : ‖strength j‖ ≤ 1 := by
  cases j with
  | wave _ => exact (norm_weight _).le
  | _ => rw [strength]; tfast

lemma amp_nonneg (j : Slot) : 0 ≤ amp j := by
  refine div_nonneg ?_ (mul_nonneg (by tfast) (abs_nonneg _))
  cases j with
  | wave _ =>
    exact fixed_nonneg_iff.mpr (inv_nonneg.mpr (speed_pos _).le)
  | _ => rw [strength]; tfast

lemma stretch_wave (i) : ‖stretch (.wave i)‖ = ‖K * C‖ := by
  rw [stretch, norm_mul, (entryK _).norm_ω]; tfast

lemma stretch_helper (a) : ‖stretch (.helper a)‖ = ‖K * Y‖ := by
  rw [stretch, norm_mul, (helperK _).norm_ω]; tfast

lemma stretch_range (j) :
    ‖stretch j‖ ∈ Icc ‖K/D^2‖ ‖K*C‖ := by
  cases j with
  | wave _ => rw [stretch_wave]; exact ⟨by tfast, le_rfl⟩
  | helper _ => rw [stretch_helper]; exact ⟨by tfast, by tfast⟩
  | extra => exact ⟨le_rfl, by rw [stretch]; tfast⟩

lemma stretch_le (j) : ‖stretch j‖ ≤ ‖K*C‖ := (stretch_range j).2

lemma stretch_gt (j) : 1 < ‖stretch j‖ :=
  lt_of_lt_of_le (by tfast : 1 < ‖K/D^2‖) (stretch_range j).1

lemma stretch_radius (j) : ‖stretch j‖⁻¹ ≤ ‖D^2/K‖ := by trop [(stretch_range j).1]

lemma sizes (j) :
    ‖K‖⁻¹ ^ 2 / ‖D‖ ^ 100 ≤ ‖amp j‖ ∧
    ‖amp j‖ ≤ ‖K‖⁻¹ ^ 2 ∧
    ‖stretch j‖⁻¹ * ‖amp j‖ ≤ ‖hM‖ := by
  rw [amp, norm_div, norm_mul, norm_abs_eq_norm]
  cases j with
  | wave _ => rw [strength, norm_weight, stretch_wave]; exact ⟨by tfast, by tfast, by tfast⟩
  | helper _ => rw [strength, stretch_helper]; exact ⟨by tfast, by tfast, by tfast⟩
  | extra => rw [strength, stretch]; exact ⟨by tfast, by tfast, by tfast⟩

omit [Capacity] in
lemma ne_of_unit {p : 𝓡} (hp : ‖p‖ = 1) : p ≠ 0 :=
  norm_pos_iff.mp (hp.symm ▸ one_pos)

omit [Capacity] in
lemma inv_gap {p q : 𝓡} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p⁻¹ - q⁻¹‖ = ‖p - q‖ := by
  rw [inv_sub_inv (ne_of_unit hp) (ne_of_unit hq), norm_div, norm_mul, hp, hq,
    one_mul, div_one, norm_sub_rev]

lemma knob_small {j : Slot} {p : 𝓡} (h : ‖knob j p‖ ≤ 1) :
    ‖p‖ = 1 ∧ ‖p - (center j)⁻¹‖ ≤ ‖stretch j‖⁻¹ := by
  unfold knob at h
  have hp : ‖p⁻¹‖ = 1 := by trop [h, stretch_gt j, center_norm j]
  constructor
  · trop [hp]
  · rw [← inv_inv p, inv_gap hp (center_norm j)]
    trop [h, stretch_gt j]

lemma knob_short {j : Slot} {p : 𝓡} (h : ‖knob j p‖ ≤ 1) :
    ‖p - 1‖ ≤ ‖D ^ 2 / K‖ := by
  refine um_via (center j)⁻¹ ?_ ?_
  · exact (knob_small h).2.trans (stretch_radius j)
  · rw [← inv_one, inv_gap (center_norm j) norm_one]
    exact (center_sub_one j).trans (by tfast)

/-- Rescaling knob coordinates also sends small derivative directions
to unit directions. -/
private lemma knob_map (j : Slot) (p : 𝓡) (hp : ‖p‖ = 1) :
    PositiveOrderJetBound {v | ‖v‖ ≤ ‖K * C‖⁻¹} (knob j) p {v | ‖v‖ ≤ 1} := by
  have g := (JetBound.id_box hp.le).inv_unit hp
  have h : JetBound {v | ‖v‖ ≤ 1} (knob j) p ‖stretch j‖ :=
    (JetBound.const _).mul_one_right
      ((g.sub (JetBound.const _)).mono (max_le le_rfl (center_norm j).le))
  exact h.map.narrow (by tfast) (by tfast) (by trop [stretch_le j])

variable [Degree] [Palette] {σ : Setting}

omit [Palette] in
/-- Everything works on the unit ball of arbitrary settings. -/
lemma turn_le (hσ : ‖σ‖ ≤ 1) (j : Slot) : ‖turn σ j‖ ≤ 1 := by
  cases j with
  | wave i => exact (norm_le_pi_norm σ i).trans hσ
  | _ => exact home_le

lemma lane_nonneg (hσ : ‖σ‖ ≤ 1) (j : Slot) (p : 𝓡) :
    0 ≤ lane σ j p :=
  mul_nonneg (amp_nonneg j) (pin.nonneg (turn_le hσ j) _)

lemma lane_norm (hσ : ‖σ‖ ≤ 1) (j : Slot) (p : 𝓡) :
    ‖lane σ j p‖ ≤ ‖amp j‖ := by
  rw [lane, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pin.cjet (turn_le hσ j) _).norm

lemma lane_short (hσ : ‖σ‖ ≤ 1) {j : Slot} {p : 𝓡} (h : lane σ j p ≠ 0) :
    ‖knob j p‖ ≤ 1 :=
  le_of_not_gt fun h' => h (by rw [lane, pin.short (turn_le hσ j) h', mul_zero])

lemma lane_cjet (hσ : ‖σ‖ ≤ 1) (j : Slot) (p : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖K * C‖⁻¹} (lane σ j) p ‖lane σ j p‖ := by
  by_cases hp : ‖p‖ = 1
  · rw [lane, norm_mul (amp j)]
    exact (JetBound.const _).mul ((pin.relative (turn_le hσ j) _).comp (knob_map _ _ hp))
  have hzero : lane σ j =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually_ne hp] with q hq
    by_contra h
    exact hq (knob_small (lane_short hσ h)).1
  rw [hzero.eq_of_nhds]
  exact (JetBound.const _).congr hzero

lemma lane_regular (hσ : ‖σ‖ ≤ 1) (j : Slot) : Regular (lane σ j) := by
  have ha : RegularOn (lane σ j) (Metric.ball 0 1) := by
    apply (RegularOn.const 0).congr
    intro p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    by_contra h
    exact hp.ne (knob_small (lane_short hσ h)).1
  have hb : RegularOn (lane σ j) {0}ᶜ :=
    (RegularOn.const _).mul ((pin.reg (turn_le hσ j)).after
      ((RegularOn.const _).mul ((RegularOn.id.inv (fun _ hp => hp)).sub (RegularOn.const _))))
  apply (ha.union hb (.ball _ _) (.compl_singleton _)).mono
  intro p _
  by_cases hp : p = 0
  · exact Or.inl (by simp [hp])
  exact Or.inr hp

variable {r : Finset Slot}

lemma le_density (hσ : ‖σ‖ ≤ 1) {j} (hj : j ∈ r) (p : 𝓡) :
    ‖lane σ j p‖ ≤ ‖density σ r p‖ :=
  norm_mono (lane_nonneg hσ ..)
    (Finset.single_le_sum (fun i _ => lane_nonneg hσ i p) hj)

lemma density_floor (hσ : ‖σ‖ ≤ 1) {j : Slot} {p : 𝓡} (hr : j ∈ r) (hp : ‖knob j p‖ < 1) :
    ‖K‖⁻¹ ^ 2 / ‖D‖ ^ 100 ≤ ‖density σ r p‖ := by
  refine le_trans ?_ (le_density hσ hr p)
  have h : ‖knob j p - 0‖ < 1 := by rwa [sub_zero]
  have hj := turn_le hσ j
  rw [lane, norm_mul, Regular.norm_eq_of_cjet (pin.reg hj) (pin.relative hj) h,
    pin.norm_zero hj, mul_one]
  exact (sizes j).1

lemma dominant {p : 𝓡} (hp : density σ r p ≠ 0) :
    ∃ j ∈ r, lane σ j p ≠ 0 ∧ ‖density σ r p‖ ≤ ‖lane σ j p‖ := by
  have hn : r.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => hp (by simp [density, he])
  obtain ⟨j, hj, hj'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hn
    (fun j => lane σ j p)
  exact ⟨j, hj, norm_pos_iff.mp ((norm_pos_iff.mpr hp).trans_le hj'), hj'⟩

variable (r)

lemma density_centers (hσ : ‖σ‖ ≤ 1) :
    ∃ s : Finset 𝓡, ∀ p : 𝓡, ∃ c ∈ s, ‖p - c‖ * ‖density σ r p‖ ≤ ‖hM‖ := by
  refine ⟨insert 1 (r.image (fun j => (center j)⁻¹)), fun p => ?_⟩
  by_cases hp : density σ r p = 0
  · refine ⟨_, Finset.mem_insert_self .., ?_⟩
    rw [hp, norm_zero, mul_zero]
    exact norm_nonneg _
  obtain ⟨j, hm, hne, hj⟩ := dominant hp
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm), ?_⟩
  exact (mul_le_mul (knob_small (lane_short hσ hne)).2 (hj.trans (lane_norm hσ j p))
    (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))).trans (sizes j).2.2

lemma density_bounds (hσ : ‖σ‖ ≤ 1) : IsKPop (density σ r) where
  reg := RegularOn.sum fun j _ => lane_regular hσ j
  nonneg p := Finset.sum_nonneg fun j _ => lane_nonneg hσ j p
  short p hp := by
    obtain ⟨_, -, hj, -⟩ := dominant hp
    exact knob_short (lane_short hσ hj)
  norm_le p := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _)
    (fun j _ => (lane_norm hσ j p).trans (sizes j).2.1)
  cjet p := JetBound.sum (norm_nonneg _) fun j hj =>
    ((lane_cjet hσ j p).mono (le_density hσ hj p)).mono_set fun _ hv =>
      ((le_div_iff₀ (by tfast : 0 < ‖K * C‖)).mpr hv).trans_eq (one_div _)
  centers := density_centers r hσ

lemma population_bounds (hσ : ‖σ‖ ≤ 1) : letI := pop σ; KPopBounds := by
  let := pop σ
  refine ⟨fun _ => density_bounds _ hσ, density_bounds _ hσ, ?_⟩
  intro p hp
  have hn : ‖p‖ = 1 := by trop [hp]
  have hw : ‖knob .extra p‖ < 1 := by
    rw [knob, stretch, center, norm_mul, ← inv_one, inv_gap hn norm_one]
    trop [hp]
  exact density_floor hσ (Finset.mem_singleton_self _) hw

omit [Degree] [Palette] in
lemma knob_helper (a : trios.Aux) (p) :
    knob (.helper a) p = Y * (ω (trios.aux a) / p - k (trios.aux a)) := by
  rw [knob, stretch, center, mul_assoc, mul_sub, mul_div_cancel₀ _ (omega_ne (helperK a)),
    div_eq_mul_inv (ω _)]

omit [Degree] [Palette] in
lemma knob_wave (i : trios.Yoke) (p) :
    knob (.wave i) p = C * (ω (entry i) / p - k (entry i)) := by
  rw [knob, stretch, center, mul_assoc, mul_sub, mul_div_cancel₀ _ (omega_ne (entryK i)),
    div_eq_mul_inv (ω _)]

lemma population_bands (hσ : ‖σ‖ ≤ 1) : letI := pop σ; KBands := by
  let := pop σ
  constructor
  · rintro l ⟨a, he⟩ p hp
    have hq : ‖ω (trios.aux a) / p - k (trios.aux a)‖ ≤ ‖rho‖ := by
      rcases he with rfl | rfl
      · exact hp
      rwa [map_neg, map_neg, neg_div, neg_sub_neg, norm_sub_rev] at hp
    have hw : ‖knob (.helper a) p‖ < 1 := by rw [knob_helper]; trop [hq]
    exact density_floor hσ (core_pool.mpr ⟨a, rfl⟩) hw
  · intro p hp
    obtain ⟨j, hj, hj', -⟩ := dominant (r := pool .core) (σ := σ) hp
    obtain ⟨a, rfl⟩ := core_pool.mp hj
    have hs := lane_short hσ hj'
    rw [knob_helper, norm_mul] at hs
    exact ⟨a, by rwa [← one_div, le_div_iff₀' (by tfast)]⟩
  · intro p hp
    obtain ⟨j, hj, hj', -⟩ := dominant (r := pool .spin) (σ := σ) hp
    obtain ⟨i, rfl⟩ := spin_pool.mp hj
    rw [lane, mul_ne_zero_iff] at hj'
    have hs := abs_le.mpr (pin.support (turn_le hσ _) hj'.2)
    refine ⟨i, i.2, ?_⟩
    rw [knob_wave, entry] at hs
    split at hs
    · exact hs
    rwa [map_neg, map_neg, neg_div, ← neg_sub', mul_neg, abs_neg] at hs

end HarmonicTransfer.Dispersion.Fit

end

end OAI.MathematicalPhysics.NavierStokes
