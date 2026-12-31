module

import Mathlib.Analysis.Real.Pi.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KCanvas.WaveTraceCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth

/-!
# Coordinates through the wall

The transition from Cartesian (exponential) to stereo, and the reference compact
metric in Cartesian. In addition to the exact metric on angular directions,
record a rough bound on the first two jets of the correction at arbitrary
nonzero radii, for estimates after division by the squared radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KCanvas

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix

section
variable [Zoom]

/-- Round correction to Minkowski. -/
def bend (p : KV 4) : KMat 4 4 := emptyMetric p - keta 4

theorem band_anti {w v : ℝ} (h : w ≤ v) : band v ⊆ band w :=
  fun _ h' => h'.imp_right fun r => r.mono h

theorem toDisk_time (p : KV 4) : toDisk p 0 = p 0 := rfl

/-! ### Thickening -/

variable {p q : KV 4} {w : ℝ}

lemma srad_eq (p : KV 4) : srad p = krad (ksp p) := by
  rw [srad, ← krad_sq, K.sqrt_sq (krad_nonneg _)]

lemma price_srad_sub (h : Price w (p - q)) : Price w (srad p - srad q) := by
  have : Price (w + w) (ksp (p-q) ⬝ᵥ ksp (p-q)) :=
    .sum (fun i _ => (h.ksp.apply i).mul (h.ksp.apply i))
  have hh : Price w (srad (p-q)) := by
    simpa only [srad, add_self_div_two] using this.sqrt
  apply hh.of_abs_le
  simp only [srad_eq, ksp_sub]
  have hp := Reads.rep (ksp p)
  have hq := Reads.rep (ksp q)
  apply le_trans _ (le_abs_self _)
  exact (hp.krad.sub hq.krad).abs.le (hp.sub hq).krad
    (.of_forall (abs_rad_sub_rad_le _ _))

lemma disc_band (hp : p ∈ band w) : disc w p ⊆ band w := by
  rintro q ⟨v, hv, h⟩
  have h' : High w (srad q - srad p) := ⟨_, hv, price_srad_sub h⟩
  rcases hp with hp | hp
  · rcases le_total (srad q) (K.pi / 2) with hq | hq
    · exact .inl hq
    refine .inr (h'.of_abs_le ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr hq)]
    exact le_trans (by gcongr) (le_abs_self _)
  · exact .inr (by simpa only [sub_add_sub_cancel] using h'.add hp)

theorem thick_band (w : ℝ) : kThick w (band w) = band w :=
  Set.Subset.antisymm (fun _ ⟨_, hx, h⟩ => disc_band hx h) subset_kThick

theorem rad_le (hp : p ∈ band 0) : srad p ≤ 1.6 := by
  have g : K.pi < 3.15 := by
    have h := K.real_strictMono Real.pi_lt_d2
    norm_num [K.pi, map_ofNat] at h ⊢
    exact h
  rcases hp with hp | hp
  · linarith
  have h := hp.abs_lt (ExactPrice.real (by norm_num : (0.01 : ℝ) ≠ 0)).low
  norm_num [map_ofNat] at h
  linarith [(abs_lt.mp h).2]

/-! ### The two defining functions -/

lemma interior_or_high (hp : p ∈ band w) : 0 ≤ factor p ∨ High w (factor p) := by
  rcases hp with hp | hp
  · left
    rcases lt_or_eq_of_le hp with hp | hp
    · rw [factor, srad_eq]
      rw [srad_eq] at hp
      have r := (Reads.rep (ksp p)).krad
      refine r.cos.nonneg ?_
      have e := r.ev_lt ((Reads.real Real.pi).div (.ofNat 2) two_ne_zero) hp
      exact e.mono fun h => (Real.cos_pos_of_mem_Ioo
        ⟨lt_of_lt_of_le (neg_neg_of_pos (half_pos Real.pi_pos)) (rad_nonneg _), h⟩).le
    · rw [factor, hp, K.cos_pi_div_two]
  · right
    obtain ⟨_, hv, h⟩ := hp
    have g := h.cos_sub
    rw [K.cos_pi_div_two, sub_zero] at g
    exact ⟨_, hv, g⟩

lemma z_exp (p : KV 4) : KESU.z (KESU.exp p) = factor p := by
  rw [factor, srad_eq]
  exact ((KSph.reads_of (S3.exp (rep (ksp p)))).ks3_z).uniq
    (Reads.rep (ksp p)).krad.cos

lemma denom_pos (hp : p ∈ band 0) : 1/2 < 1 + KESU.z (KESU.exp p) := by
  rw [z_exp]
  rcases interior_or_high hp with h | h
  · linarith
  have g := h.abs_lt (ExactPrice.real (by norm_num : (1/2:ℝ) ≠ 0)).low
  norm_num [map_ofNat] at g
  linarith [(abs_lt.mp g).1]

theorem wall_factor (hp : p ∈ band 0) : kZ (toDisk p) = factor p := by
  rw [toDisk, ← KESU.z_unstereo, KESU.unstereo_stereo, z_exp]
  exact ((by norm_num : (0 : K) < 1/2).trans (denom_pos hp)).ne'

lemma disk_eqn (hp : p ∈ band 0) :
    (1 + factor p) * (1 + srad (toDisk p) ^ 2) = 2 := by
  rw [← wall_factor hp, kZ, add_sub_cancel, srad_eq, krad_sq, KSph.factor]
  exact div_mul_cancel₀ _ (KSph.one_add_dot_pos _).ne'

lemma disk_bound (hp : p ∈ band 0) : 1 + srad (toDisk p) ^ 2 ≤ 4 := by
  have h := denom_pos hp
  rw [z_exp] at h
  nlinarith [disk_eqn hp]

theorem through (hw : 0 ≤ w) :
    Set.MapsTo toDisk (band w) {q | srad q ≤ 1 ∨ High w (srad q - 1)} := by
  intro p hp
  have h₀ := band_anti hw hp
  have he := disk_eqn h₀
  rcases interior_or_high hp with h | h
  · left
    nlinarith
  · right
    have hr : Price 0 (1 + srad (toDisk p) ^ 2) :=
      (Price.ofNat 4).of_abs_le (by
        rw [abs_of_nonneg (by positivity)]
        exact le_trans (disk_bound h₀) (le_abs_self 4))
    have g := h.neg.mul_price hr
    have eo : -factor p * (1 + srad (toDisk p) ^ 2) =
        (srad (toDisk p) + 1) * (srad (toDisk p) - 1) := by linarith
    rw [add_zero, eo] at g
    apply g.of_abs_le
    have hpos : 0 ≤ srad (toDisk p) := by rw [srad_eq]; exact krad_nonneg _
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (le_trans (by linarith) (le_abs_self _))

end

class Transit : Prop where
  regular_toDisk [Zoom] : RegularZ 0 toDisk (band 0)
  regular_jac [Zoom] : RegularZ 0 (Cal.Jac toDisk) (band 0)
  regular_factor [Zoom] : RegularZ 0 factor (band 0)
  regular_empty [Zoom] : RegularZ 0 emptyMetric (band 0)
  maps_disc [Zoom] {w : ℝ} {p : KV 4} : 0 ≤ w → p ∈ band 0 →
    Set.MapsTo toDisk (disc w p) (disc w (toDisk p))
  price_jac [Zoom] {p : KV 4} : p ∈ band 0 → Price 0 (Cal.Jac toDisk p)
  unit_jac [Zoom] {p : KV 4} : p ∈ band 0 → ExactPrice 0 (Cal.Jac toDisk p).det

  radius [Zoom] {p : KV 4} : p ∈ band 0 → 2 * K.arctan (srad (toDisk p)) = srad p
  direction [Zoom] {p : KV 4} : p ∈ band 0 → sdir (toDisk p) = sdir p
  jac_center [Zoom] {p : KV 4} : srad p = 0 →
    Cal.Jac toDisk p = Matrix.diagonal (vec4 1 (1/2) (1/2) (1/2))
  d_jac_center [Zoom] {p : KV 4} : srad p = 0 → ∀ a, Cal.D a (Cal.Jac toDisk) p = 0

  center [Zoom] {p : KV 4} : srad p = 0 → emptyMetric p = keta 4
  formula [Zoom] {p : KV 4} : p ∈ band 0 → srad p ≠ 0 →
    emptyMetric p = keta 4 + ((K.sin (srad p) / srad p)^2 - 1) •
      (1 - KerrK.square dt - KerrK.square (dr p))
  invariant [Zoom] {p : KV 4} {O : KMat 3 3} : p ∈ band 0 → Oᵀ * O = 1 → ∀ t,
    (KESU.spatialBlock O)ᵀ * emptyMetric (ktx t (O *ᵥ ksp p)) * KESU.spatialBlock O =
      emptyMetric p

  bend_time [Zoom] {p : KV 4} : p ∈ band 0 →
    ∀ {n : ℕ} (v : Fin n → Fin 4), 0 ∈ Set.range v →
      iterZ n bend p (fun i => Pi.single (v i) 1) = 0
  bend_bound [Zoom] : ∃ C : ℕ, ∀ p ∈ band 0, ∀ n, n ≤ 2 → ∀ (v : Fin n → Fin 4), ∀ i j,
    |iterZ n bend p (fun k => Pi.single (v k) 1) i j| ≤ C * srad p ^ (2 - n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KCanvas
