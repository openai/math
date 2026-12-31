module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.VectorOps

/-!
# Chord norms in axial coordinates

Geometry used at collars in Paper II. Points at nonnegative
radii in two half-meridians, in space. The meridian separation
and the distance around the angle (wrapped and weighted by
radius) both are controlled by the spatial separation.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
namespace HarmonicTransfer.MovingLoop

open AsymptoticField
variable [Scale]
variable {x y : 𝓡 × 𝓡} {a b : 𝓡}

private lemma cosine (a b : 𝓡) (x y : 𝓡 × 𝓡) :
    ‖rev a x - rev b y‖ ^ 2 =
      ‖((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) + 2 * (x.1 * y.1) * (1 - ccos (a - b))‖ := by
  rw [← norm_dotProduct_self]
  congr 1
  rw [dotProduct, Fin.sum_univ_three, ccos_sub]
  change (x.1 * ccos a - y.1 * ccos b) * (x.1 * ccos a - y.1 * ccos b) +
    (x.1 * csin a - y.1 * csin b) * (x.1 * csin a - y.1 * csin b) +
    (x.2 - y.2) * (x.2 - y.2) = _
  linear_combination x.1 ^ 2 * csin_sq_add_ccos_sq a + y.1 ^ 2 * csin_sq_add_ccos_sq b

private lemma side (x y : 𝓡 × 𝓡) :
    ‖(x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2‖ = ‖x - y‖ ^ 2 := by
  rw [norm_add_of_nonneg (sq_nonneg _) (sq_nonneg _), norm_pow, norm_pow,
    Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact (MonotoneOn.map_max (s := Set.Ici 0) (f := (· ^ 2))
    (fun _ hx _ _ h => pow_le_pow_left₀ hx h _) (norm_nonneg _) (norm_nonneg _)).symm

lemma norm_rev_sub (a : 𝓡) (x y : 𝓡 × 𝓡) :
    ‖rev a x - rev a y‖ = ‖x - y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), cosine, sub_self, ccos_zero, sub_self,
    mul_zero, add_zero, side]

lemma meridian_le_rev (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (a b : 𝓡) :
    ‖x - y‖ ≤ ‖rev a x - rev b y‖ := by
  have : 0 ≤ 1 - ccos (a - b) := sub_nonneg.mpr (le_trans (le_abs_self _) (abs_ccos_le_one _))
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), cosine, ← side]
  exact AsymptoticField.norm_mono (by positivity) (le_add_of_nonneg_right (by positivity))

lemma angle_rev (h : |a - b| ≤ cpi) (x : 𝓡 × 𝓡) :
    ‖rev a x - rev b x‖ = ‖x.1‖ * ‖a - b‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), cosine, sub_self, sub_self]
  simp [norm_one_sub_ccos h, mul_pow, ← sq]

private lemma angle_le (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (a b : 𝓡) :
    ‖rev b x - rev a x‖ ≤ ‖rev b y - rev a x‖ :=
  um_trans (um_symm ((norm_rev_sub ..).trans_le (meridian_le_rev hy hx b a))) le_rfl

theorem rev_chord_abs {y y' : 𝓡 × 𝓡} (hy : 0 ≤ y.1) (hy' : 0 ≤ y'.1)
    {a b : 𝓡} (h : |b - a| ≤ cpi) :
    ‖rev b y' - rev a y‖ = max ‖y' - y‖ (‖y.1‖ * ‖b - a‖) := by
  have hm := meridian_le_rev hy' hy b a
  rw [← angle_rev h]
  apply le_antisymm
  · rw [← norm_rev_sub b y']
    exact um_triangle ..
  · exact max_le hm (angle_le hy hy' a b)

lemma rev_period (b : 𝓡) {k} (hk : k ∈ cInt) (x : 𝓡 × 𝓡) :
    rev (b + 2 * cpi * k) x = rev b x := by
  rw [rev, rev, ccos, csin, wave_add, wave_two_pi_mul hk, mul_one]
  rfl

private lemma angle_global (a b : 𝓡) :
    ∃ k ∈ cInt, ∀ x, ‖rev a x - rev b x‖ = ‖x.1‖ * ‖a - b - 2 * cpi * k‖ := by
  obtain ⟨k, hk, h⟩ := exists_cInt_shift (a - b) two_mul_cpi_pos
  refine ⟨k, hk, fun x => ?_⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero, sub_sub] at h
  rw [sub_sub, ← angle_rev h, rev_period b hk]

theorem rev_eq_iff (hx : 0 < x.1) (hy : 0 ≤ y.1) :
    rev a x = rev b y ↔ x = y ∧ (a - b) / (2 * cpi) ∈ cInt := by
  have hne := two_mul_cpi_pos.ne'
  constructor
  · intro h
    obtain rfl : x = y := by simpa [h, sub_eq_zero] using meridian_le_rev hx.le hy a b
    obtain ⟨k, hk, e⟩ := angle_global a b
    have eq : a - b = 2 * cpi * k := by simpa [h, hx.ne', sub_eq_zero] using (e x).symm
    rw [eq, mul_div_cancel_left₀ _ hne]
    exact ⟨rfl, hk⟩
  · rintro ⟨rfl, h⟩
    simpa only [mul_div_cancel₀ _ hne, add_sub_cancel] using rev_period b h x

/-- Displacements of meridian points, revolved. -/
theorem spin_lip {d e : 𝓡 × 𝓡} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1)
    {K : ℝ} (hk : 0 ≤ K)
    (hd : ‖d.1‖ ≤ K * ‖x.1‖) (he : ‖d - e‖ ≤ K * ‖x - y‖)
    (a b : 𝓡) :
    ‖rev a d - rev b e‖ ≤ K * ‖rev a x - rev b y‖ := by
  refine um_via (rev b d) ?_ ?_
  · rw [norm_sub_rev, norm_sub_rev (rev a x)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (angle_le hx hy a b) hk)
    obtain ⟨_, _, h⟩ := angle_global b a
    rw [h, h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  · rw [norm_rev_sub]
    exact he.trans (mul_le_mul_of_nonneg_left (meridian_le_rev hx hy ..) hk)

end HarmonicTransfer.MovingLoop

/-!
## Local chord estimates

Elementary geometry lemmas used for both the reference collar
and the rail. We get exact chord norm in local chart scales, hence
also exact norm for the differential.
-/

namespace HarmonicTransfer.Gap
open AsymptoticField MovingLoop Meridian Set Metric Filter
open scoped FastCol Topology
variable [Scale]

scoped instance gapUltra : IsUltrametricDist (𝓡 × 𝓡) := ModelVectorSpace.ultraDist

/-- Revolve meridian vectors. -/
@[expose] noncomputable def spin (a : 𝓡) : (𝓡 × 𝓡) →ₗ[𝓡] AsymptoticVector3 where
  toFun := rev a
  map_add' x y := by ext i; fin_cases i <;> simp [rev, add_mul]
  map_smul' c x := by ext i; fin_cases i <;> simp [rev, mul_assoc]

theorem spin_add (a) (x y) :
    rev a (x + y) = rev a x + rev a y := map_add (spin a) x y

theorem rev_norm (θ : 𝓡) (x : 𝓡 × 𝓡) : ‖rev θ x‖ = ‖x‖ := by
  have h : rev θ 0 = 0 := map_zero (spin θ)
  simpa only [h, sub_zero] using norm_rev_sub θ x 0

theorem radial_rev (θ : 𝓡) (x : 𝓡 × 𝓡) :
    max ‖rev θ x 0‖ ‖rev θ x 1‖ = ‖x.1‖ := by
  change max ‖x.1 * cre (wave θ)‖ ‖x.1 * cim (wave θ)‖ = _
  rw [norm_mul, norm_mul, ← mul_max_of_nonneg _ _ (norm_nonneg x.1),
    ← norm_eq_max, norm_wave, mul_one]

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

variable {f : X → Y} {x y : X} {r A : ℝ} (hf : Regular f) (h : ‖y - x‖ < r)
variable (j : ∀ z, ‖z - x‖ < r → JetBound (closedBall 0 r) f z A)

include h in
private theorem seg {s : 𝓡} (hs : s ∈ Icc 0 1) :
    ‖x + s • (y - x) - x‖ < r := by
  rw [add_sub_cancel_left]
  exact (um_smul_left (col_unit_le hs) le_rfl).trans_lt h

include hf h j

theorem short_secant :
    ‖f y - f x‖ ≤ ‖y - x‖ * (A / r) := by
  nth_rw 1 [← add_sub_cancel x y]
  exact hf.ni.segment_le hf.diff (fun _ _ => trivial) fun _ hs =>
    ((j _ (seg h hs)).dirDerivWithin_ball ((norm_nonneg _).trans_lt h) _).norm

theorem short_linear :
    ‖f y - f x - dirDerivWithin univ (y - x) f x‖ ≤ ‖y - x‖ / r * (‖y - x‖ * (A / r)) := by
  nth_rw 1 [← add_sub_cancel x y]
  have hr := (norm_nonneg _).trans_lt h
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hf.linearize_le uniqueDiffOn_univ (fun _ _ => trivial) fun _ hs =>
    (((j _ (seg h hs)).dirDerivWithin_ball hr _).dirDerivWithin_ball hr _).norm

end

/-- An isometric frame (for the max norm). "Normal" denotes a transverse
chart direction, not necessarily Euclidean-normal. -/
structure Tight (ν τ : 𝓡 × 𝓡) : Prop where
  normal : ‖ν‖ ≤ 1
  tangent : ‖τ‖ ≤ 1
  det : ‖wedge ν τ‖ = 1

theorem radius_of_near {x y : 𝓡 × 𝓡} (hx : 0 < x.1) (h : ‖y - x‖ < ‖x.1‖) :
    0 < y.1 ∧ ‖y.1‖ = ‖x.1‖ := by
  have d : ‖y.1 - x.1‖ < ‖x.1‖ := (norm_fst_le (y - x)).trans_lt h
  exact ⟨col_pos hx.le d, um_eq_of_near d⟩

theorem Tight.iso {ν τ : 𝓡 × 𝓡} (h : Tight ν τ) (a b : 𝓡) :
    ‖a • τ + b • ν‖ = max ‖a‖ ‖b‖ := by
  apply le_antisymm
  · exact um_add' (um_smul_right le_rfl h.tangent) (um_smul_right le_rfl h.normal)
  · apply max_le
    · simpa [h.det] using (norm_wedge_le ν (a • τ + b • ν)).trans
        (mul_le_of_le_one_left (norm_nonneg _) h.normal)
    · simpa [h.det] using (norm_wedge_le (a • τ + b • ν) τ).trans
        (mul_le_of_le_one_right (norm_nonneg _) h.tangent)

/-- Chord with small tangent error and unit-rate normal.
Here `a` will be label difference times metric coefficient. -/
theorem Tight.chord {ν τ ν' y y' : 𝓡 × 𝓡} (h : Tight ν τ) {a : 𝓡} {c : ℝ}
    (hc : c < 1) (hy : ‖y' - y - a • τ‖ ≤ c * ‖a‖)
    (hν : ‖ν' - ν‖ ≤ ‖a‖) (z : 𝓡) {z' : 𝓡} (hz' : ‖z'‖ < 1) :
    ‖y' + z' • ν' - (y + z • ν)‖ = max ‖a‖ ‖z' - z‖ := by
  rw [← h.iso]
  apply um_eq_rel (max_lt hc hz')
  rw [h.iso, show y' + z' • ν' - (y + z • ν) - (a • τ + (z' - z) • ν) =
    y' - y - a • τ + z' • (ν' - ν) by rw [sub_smul, smul_sub]; abel]
  apply um_add
  · exact hy.trans (mul_le_mul (le_max_left ..) (le_max_left ..) (norm_nonneg _) (by positivity))
  · exact norm_smul_le_of_le (le_max_right ..) (hν.trans (le_max_left ..))

/-- Chord with nearby angles. -/
theorem rev_chord {y y' : 𝓡 × 𝓡} (hy : 0 ≤ y.1) (hy' : 0 ≤ y'.1)
    {a b : 𝓡} (h : ‖b - a‖ < 1) :
    ‖rev b y' - rev a y‖ = max ‖y' - y‖ (‖y.1‖ * ‖b - a‖) := by
  exact rev_chord_abs hy hy' (col_abs_lt cpi_pos.le (by simpa using h)).le

/-- Local label metric in a 3D tube. -/
@[expose] noncomputable def tariff (g r : ℝ) (v : AsymptoticVector3) : ℝ :=
  max (max (g * ‖v 0‖) ‖v 2‖) (r * ‖v 1‖)

theorem tariff_smul (g r : ℝ) (a : 𝓡) (v : AsymptoticVector3) :
    tariff g r (a • v) = ‖a‖ * tariff g r v := by
  simp only [tariff, Pi.smul_apply, norm_smul,
    mul_max_of_nonneg _ _ (norm_nonneg a), mul_left_comm ‖a‖ g, mul_left_comm ‖a‖ r]

theorem tariff_zero {g r : ℝ} (hg : 0 < g) (hr : 0 < r) {v : AsymptoticVector3}
    (h : tariff g r v = 0) : v = 0 := by
  obtain ⟨⟨h₀, h₂⟩, h₁⟩ := (show (g * ‖v 0‖ ≤ 0 ∧ ‖v 2‖ ≤ 0) ∧ r * ‖v 1‖ ≤ 0 from by
    simpa only [tariff, max_le_iff] using h.le)
  ext i; fin_cases i
  · exact norm_le_zero_iff.mp (le_of_not_gt fun e => h₀.not_gt (mul_pos hg e))
  · exact norm_le_zero_iff.mp (le_of_not_gt fun e => h₁.not_gt (mul_pos hr e))
  · exact norm_le_zero_iff.mp h₂

variable {f : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3} {g r : ℝ}

theorem rate_of_chord (hf : DifferentiableAt 𝓡 f x)
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ = tariff g r (y - x)) (v : AsymptoticVector3) :
    ‖fderiv 𝓡 f x v‖ = tariff g r v := by
  rw [← dirDerivWithin_univ]
  exact dirDerivWithin_homogeneous hf (p := tariff g r) (tariff_smul g r) h v

theorem bijective_of_rate (hg : 0 < g) (hr : 0 < r)
    (h : ∀ v, ‖fderiv 𝓡 f x v‖ = tariff g r v) :
    Function.Bijective (fderiv 𝓡 f x) := by
  have inj : Function.Injective (fderiv 𝓡 f x) := by
    intro y z e
    apply sub_eq_zero.mp
    apply tariff_zero hg hr
    rw [← h, map_sub, e, sub_self, norm_zero]
  exact ⟨inj, (LinearMap.injective_iff_surjective (f := (fderiv 𝓡 f x).toLinearMap)).mp inj⟩

end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes
