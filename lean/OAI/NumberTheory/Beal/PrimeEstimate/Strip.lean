module

public import OAI.NumberTheory.Beal.PrimeEstimate.Right
import OAI.NumberTheory.Beal.PrimeEstimate.Disk

/-! # Zero-free strip

Classical de la Vallée Poussin argument for the Riemann zeta function,
using the log derivative lower bound of `Disk`. We use a large parameter
`L` and explicit constants and get strip width `1/(10^9 * L)` up to height
`exp(10*L)` (and indeed a wider strip before estimating the log derivative).
-/

noncomputable section

open Complex Filter Metric

namespace OAI.NumberTheory.Beal.PrimeEstimate

public structure Large (L : ℝ) : Prop where
  one : 1 ≤ L
  big : 10^24 * L^2 ≤ Real.exp L

@[expose] public def width (L : ℝ) := 1 / (10^9 * L)
@[expose] public def height (L : ℝ) := Real.exp (10*L)

variable {L : ℝ}

public lemma Large.pos (h : Large L) : 0 < L := zero_lt_one.trans_le h.one

public lemma Large.exp (h : Large L) : 10^24 ≤ Real.exp L :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h.one)).trans h.big

public lemma Large.width_pos (h : Large L) : 0 < width L := by
  have := h.pos
  unfold width
  positivity

public lemma Large.width_le (h : Large L) : width L ≤ 1 / 10^9 :=
  one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) h.one)

public lemma Large.height (h : Large L) : 1 ≤ OAI.NumberTheory.Beal.PrimeEstimate.height L :=
  Real.one_le_exp (by linarith [h.one])

public lemma eventually_large : ∀ᶠ L in atTop, Large L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop (10^24))] with L hL hh
  exact ⟨hL,(le_div_iff₀ (by positivity)).mp hh⟩

variable {c : ℂ}

lemma disk_re {z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : c.re - r < z.re := by
  have := re_le_norm (c-z)
  rw [sub_re, ← dist_eq, dist_comm] at this
  linarith [mem_ball.mp hz]

lemma disk_Fdiff (hc : 1 < c.re) : DifferentiableOn ℂ F (ball c (1/2)) :=
  fun _ hz => (F_diff (by linarith [disk_re hz])).differentiableWithinAt

lemma ratio_bound (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height L) :
    ∀ z ∈ ball c (1/2), ‖F z‖ ≤ Real.exp (21*L) * ‖F c‖ := by
  intro z hz
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hz' : 1/2 ≤ z.re := by linarith [disk_re hz]
  have ht := h.height
  have hzsmall : ‖z‖ ≤ 7 * height L := by
    rw [← dist_zero_right]
    apply (dist_triangle z c 0).trans
    rw [dist_zero_right]
    have hn := norm_le_abs_re_add_abs_im c
    rw [abs_of_pos (show 0 < c.re by linarith)] at hn
    linarith [mem_ball.mp hz, dist_comm c z]
  have hcenter : 140 ≤ Real.exp L * ‖F c‖ := by
    have hlow : (width L)^2 / 2 ≤ ‖F c‖ := by
      have hh : (width L)^2 ≤ (c.re-1)^2 :=
        pow_le_pow_left₀ h.width_pos.le (by linarith) 2
      linarith [F_lower hc' hc₂]
    calc
      _ ≤ 10^24 * L^2 * ((width L)^2 / 2) := by
        have := h.pos
        unfold width
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul h.big hlow (by positivity) (by positivity)
  apply (F_bound hz').trans
  calc
    _ ≤ (7 * height L) * (20 * height L) :=
      mul_le_mul hzsmall (by linarith) (by positivity) (by linarith)
    _ = (height L)^2 * 140 := by ring
    _ ≤ (height L)^2 * (Real.exp L * ‖F c‖) := by gcongr
    _ = _ := by
      rw [height, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 10*L + 10*L + L = 21*L by ring]

lemma W_strip (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height L) :
    (W c).re ≤ ‖c-1‖⁻¹ + 2688 * L ∧
      ∀ ρ : ℂ, dist ρ c < 1/8 → F ρ = 0 →
        (W c).re ≤ ‖c-1‖⁻¹ + 2688 * L - (1/(c-ρ)).re := by
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hl (z) (_hz : z ∈ ball c (1/2)) (he : F z = 0) : z.re ≤ c.re :=
    le_of_not_gt fun hg => F_ne (hc'.trans hg) he
  obtain ⟨h₁,h₂⟩ := disk_lower (by norm_num) (by linarith [h.one])
    (disk_Fdiff hc') (F_ne hc') hl (ratio_bound h hc hc₂ hi)
  have hp := re_le_norm (1/(c-1))
  rw [norm_div, norm_one, one_div ‖c-1‖] at hp
  rw [W_eq hc',sub_re]
  refine ⟨by linarith, ?_⟩
  intro ρ hρ he
  linarith [h₂ ρ (mem_ball.mpr (by linarith)) he]

lemma zero_far {z : ℂ} (hz : 1/2 ≤ z.re) (h : F z = 0) : 1/2 ≤ ‖z-1‖ := by
  have hn : z ≠ 0 := by intro he; rw [he, zero_re] at hz; linarith
  rw [F,mul_eq_zero] at h
  have hh := congrArg (fun x => ‖x‖) (eq_neg_of_add_eq_zero_left (h.resolve_left hn))
  rw [norm_one,norm_neg,norm_mul] at hh
  have hb := growth_floorErr.norm_lap (show 0 < z.re by linarith)
  have hb₂ := hb.trans (show 1/(z.re-0) ≤ 2 from (div_le_iff₀ (by linarith)).mpr (by linarith))
  linarith [mul_le_mul_of_nonneg_left hb₂ (norm_nonneg (z-1))]

lemma pole_high (σ t : ℝ) (ht : 1/4 ≤ |t|) :
    ‖(⟨σ,t⟩ : ℂ) - 1‖⁻¹ ≤ 4 := by
  have h : 1/4 ≤ ‖(⟨σ,t⟩ : ℂ) - 1‖ :=
    ht.trans (by simpa using abs_im_le_norm ((⟨σ,t⟩ : ℂ) - 1))
  exact (inv_anti₀ (by norm_num) h).trans (by norm_num)

lemma zero_free (h : Large L) {ρ : ℂ} (hr : 1 - 100 * width L ≤ ρ.re)
    (hi : |ρ.im| ≤ 2 * height L) : F ρ ≠ 0 := by
  intro he
  have hd := h.width_pos
  have hd' := h.width_le
  have hr' : ρ.re ≤ 1 := le_of_not_gt fun hh => F_ne hh he
  have ht := h.height
  let t := ρ.im
  have ht' : 1/4 ≤ |t| := by
    have hn := norm_le_abs_re_add_abs_im (ρ-1)
    rw [sub_re,one_re,abs_of_nonpos (by linarith),sub_im,one_im,sub_zero] at hn
    unfold t
    linarith [zero_far (by linarith) he]
  let σ := 1 + 1000 * width L
  have hs : 1 < σ := by unfold σ; linarith
  have hs' : 1 + width L ≤ σ := by unfold σ; linarith
  have hs₂ : σ ≤ 2 := by unfold σ; linarith
  have hpos := three_four_one hs t
  have h₁ := (W_strip h (c := ⟨σ,0⟩) hs' hs₂
    (show |(0:ℝ)| ≤ 4 * height L by rw [abs_zero]; linarith)).1
  have h₂ := (W_strip h (c := ⟨σ,t⟩) hs' hs₂
    (show |ρ.im| ≤ 4 * height L by linarith)).2 ρ
  have h₃ := (W_strip h (c := ⟨σ,2*t⟩) hs' hs₂
    (show |2*ρ.im| ≤ 4 * height L by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)).1
  have e₁ : ‖(⟨σ,0⟩ : ℂ) - 1‖⁻¹ = 1000000 * L := by
    change ‖(σ : ℂ) - 1‖⁻¹ = _
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith)]
    unfold σ width
    rw [add_sub_cancel_left]
    have := h.pos
    field_simp
    ring
  have hp : 0 < σ - ρ.re := by linarith
  have hp' : σ - ρ.re ≤ 1100 * width L := by unfold σ; linarith
  have e : (⟨σ,t⟩ : ℂ) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [t]
  have dist' : dist ρ ⟨σ,t⟩ < 1/8 := by
    rw [dist_comm,dist_eq,e,norm_real,Real.norm_of_nonneg hp.le]
    linarith
  specialize h₂ dist' he
  rw [e, ← ofReal_one, ← ofReal_div, ofReal_re, ofReal_one] at h₂
  have hinv : 900000 * L ≤ 1 / (σ - ρ.re) := by
    refine le_trans ?_ (one_div_le_one_div_of_le hp hp')
    have := h.pos
    unfold width
    field_simp
    norm_num
  have ht₂ : 1/4 ≤ |2*t| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  linarith only [hpos,h₁,h₂,h₃,e₁,hinv,h.one,pole_high σ t ht',pole_high σ _ ht₂]

/-- Logarithmic derivative (with pole subtracted and constant adjusted)
holomorphic and controlled through the strip. -/
public theorem D_strip (h : Large L) {z : ℂ} (hl : 1 - width L ≤ z.re)
    (hr : z.re ≤ 1 + width L) (hi : |z.im| ≤ height L) :
    DifferentiableAt ℂ D z ∧ ‖D z‖ ≤ Real.exp L := by
  have hd := h.width_pos
  have hd' := h.width_le
  have ht := h.height
  let c : ℂ := ⟨1 + width L, z.im⟩
  have hc : c.re = 1 + width L := rfl
  have hz : dist z c ≤ 2 * width L := by
    rw [dist_eq]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,hc,show z.im - c.im = 0 by simp [c],
      abs_zero,add_zero,abs_of_nonpos (by linarith)]
    linarith
  have hn (w : ℂ) (hw : w ∈ ball c (8 * width L)) : F w ≠ 0 := by
    apply zero_free h (by linarith [disk_re hw])
    have hi' := abs_im_le_norm (w-c)
    rw [sub_im, ← dist_eq, show c.im = z.im from rfl] at hi'
    linarith [abs_sub_abs_le_abs_sub w.im z.im,mem_ball.mp hw]
  refine ⟨D_diff (by linarith) (hn z (mem_ball.mpr (by linarith))), ?_⟩
  have hsub : ball c (8*width L) ⊆ ball c (1/2) := ball_subset_ball (by linarith)
  have hb := ratio_bound h hc.ge (by linarith) (show |z.im| ≤ _ by linarith)
  have hL := h.pos
  have hlog := disk_free (z := z) (by positivity) (by positivity)
    ((disk_Fdiff (by linarith)).mono hsub) hn (fun w hw => hb w (hsub hw)) (by linarith)
  rw [D]
  apply (norm_sub_le ..).trans
  rw [norm_neg,norm_one]
  refine (add_le_add le_rfl hlog).trans (le_trans ?_ h.big)
  rw [show 16 * (21 * L) / (8 * width L) = 42000000000 * L ^ 2 by
    unfold width
    field_simp
    ring]
  linarith [one_le_pow₀ (n := 2) h.one]

end OAI.NumberTheory.Beal.PrimeEstimate
