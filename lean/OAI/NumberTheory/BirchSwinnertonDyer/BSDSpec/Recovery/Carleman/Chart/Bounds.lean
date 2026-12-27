module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart.Holder

/-!
# Bounds for the conformal map
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart

open Complex Filter Set
open scoped Real Topology

/-! ## Diameter maximum and monotonicity -/

section Axis

local notation "K" => (2 / (3 * Real.sqrt 3))

variable {t : ℂ}

private lemma ray (ht : t ∈ domain) (h : t.re = 0) :
    (w t ^ 2).im = Real.sqrt 3 * (w t ^ 2).re := by
  have b := w_quad ht
  have h₀ : (w t ^ 3).im = 0 := by rw [cube_w ht, frac_im, h]; simp
  rw [cube_im] at h₀
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (neg_ne_zero.mpr b.2.ne))
  have hs : -(w t).im = Real.sqrt 3 * (w t).re := by
    apply (sq_eq_sq₀ (neg_nonneg.mpr b.2.le) (mul_nonneg (by positivity) b.1.le)).mp
    rw [neg_sq, he, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [sq, mul_im, mul_re, ←sq, ←sq, he]
  linear_combination - 2 * (w t).re * hs

private def P (t : ℂ) := psi (w t ^ 2)

private lemma back (ht : t ∈ domain) : frac (P t) = w t ^ 2 :=
  frac_psi (sq_sector (w_quad ht))

private lemma right (ht : t ∈ domain) : 0 < (P t).re :=
  frac_lower.mp (by rw [back ht]; exact sq_lower (w_quad ht))

private lemma gP (t : ℂ) : g t = 2/3 * P t := g_psi t

private lemma circle (ht : t ∈ domain) (h : t.re = 0) :
    3 * ‖P t‖^2 + 2 * (Real.sqrt 3 * (P t).re) = 3 := by
  have hp := right ht
  have hd : P t + I ≠ 0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e] at hp
    simp at hp
  have e := ray ht h
  rw [← back ht, frac_im, frac_re, ← mul_div_assoc,
    div_left_inj' (normSq_pos.mpr hd).ne'] at e
  linear_combination -Real.sqrt 3 * e -
    (‖P t‖^2 - 1) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private lemma residual (ht : t ∈ domain) (h : t.re = 0) :
    (1 - Real.sqrt 3 * (P t).re) * (3 + Real.sqrt 3 * (P t).re) = 3 * (P t).im^2 := by
  have e := circle ht h
  rw [← normSq_eq_norm_sq, normSq_apply] at e
  linear_combination -e - (P t).re^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private lemma diameter (ht : t ∈ domain) (h : t.re = 0) : (g t).re ≤ K ∧ ‖g t‖ ≤ 2/3 := by
  have hp := right ht
  have hs : 0 < Real.sqrt 3 * (P t).re := by positivity
  rw [gP]
  constructor
  · rw [mul_re, le_div_iff₀ (by positivity)]
    have r : 0 ≤ 1 - Real.sqrt 3 * (P t).re := by
      apply nonneg_of_mul_nonneg_left _ (show 0 < 3 + Real.sqrt 3 * (P t).re by positivity)
      rw [residual ht h]
      positivity
    norm_num
    linarith
  · rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    nlinarith [circle ht h]

/-- Maximum principle, applied on a slice of fixed Im g to bound both the real part and
the modulus at once. Exclude an interior maximum by openness (here by `surj_g` and
the quantitative continuity `separation` of the inverse). At boundary of the domain
the real part is zero; on the diameter we have both bounds by direct calculation. -/
lemma left (ht : t ∈ domain) (h : t.re ≤ 0) : (g t).re ≤ K ∧ ‖g t‖ ≤ 2/3 := by
  let S := Metric.closedBall (0:ℂ) 1 ∩ {x | x.re ≤ 0} ∩
    (closure domain ∩ {x | (extG x).im = (g t).im})
  have hc : IsCompact S := by
    apply IsCompact.inter_right
    · exact (isCompact_closedBall ..).inter_right (isClosed_le continuous_re continuous_const)
    exact (continuous_im.comp_continuousOn extG_cont).preimage_isClosed_of_isClosed
      isClosed_closure (isClosed_singleton (x := (g t).im))
  have mem {x : ℂ} (hx : x ∈ domain) (hr : x.re ≤ 0) (hi : (g x).im = (g t).im) :
      x ∈ S := by
    exact ⟨⟨Metric.mem_closedBall.mpr (by
        simpa using ((show ‖x‖ < 1 ∨ 0 < x.re from hx).resolve_right (not_lt.mpr hr)).le),
      hr⟩, subset_closure hx, (show (extG x).im = _ by rwa [extG_eq hx])⟩
  have hst := mem ht h rfl
  obtain ⟨y,hy,maximal⟩ := hc.exists_isMaxOn ⟨t,hst⟩
    ((continuous_re.comp_continuousOn extG_cont).mono (fun _ hx => hx.2.1))
  have H {x} (hx : x ∈ domain) (hs : x ∈ S) : (g x).re ≤ (extG y).re := by
    rw [← extG_eq hx]
    exact maximal hs
  have hle := H ht hst
  have hd : y ∈ domain := by
    by_contra ho
    rw [boundary hy.2.1 ho] at hle
    exact (g_pos ht).not_ge hle
  have hi : (g y).im = (g t).im := by rw [← extG_eq hd]; exact hy.2.2
  have e : y.re = 0 := by
    by_contra he
    let d := -y.re/30
    have hd' : 0 < d := div_pos (neg_pos.mpr (lt_of_le_of_ne hy.1.2 he)) (by norm_num)
    have hp : 0 < (g y + d).re := by simpa using add_pos (g_pos hd) hd'
    obtain ⟨x,hx,hg⟩ := surj_g hp
    have hl : x.re ≤ 0 := by
      have a := separation hx hd
      rw [hg, dist_eq_norm, dist_eq_norm, add_sub_cancel_left,
        Complex.norm_real, Real.norm_of_nonneg hd'.le] at a
      have b := re_le_norm (x-y)
      rw [sub_re] at b
      dsimp [d] at a
      linarith
    have hmax := H hx (mem hx hl (by simp [hg, hi]))
    rw [extG_eq hd, hg, add_re, ofReal_re] at hmax
    linarith
  rw [extG_eq hd] at hle
  obtain ⟨hr,hn⟩ := diameter hd e
  refine ⟨hle.trans hr, le_trans ?_ hn⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [← normSq_eq_norm_sq, normSq_apply, hi]
  nlinarith [g_pos ht]

-- On the closed left half-disk this also gives the real-part bound: `extG` agrees by
-- `extG_eq` and has `boundary` real part zero (the closed disk lies in the closure).
section RealAxis

variable {x : ℝ}

lemma domain_real (hx : -1 < x) : (x:ℂ) ∈ domain := by
  rcases le_or_gt x 0 with h|h
  · exact .inl (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith)
  exact .inr h

lemma domain_zero : (0:ℂ) ∈ domain := .inl (by simp)

private lemma w_unit (ht : t ∈ domain) (hi : t.im = 0) : ‖w t‖ = 1 := by
  apply (Odd.strictMono_pow (by decide : Odd 3)).injective
  dsimp only
  rw [← norm_pow, cube_w ht, one_pow, norm_frac ht, hi]

lemma strain_real (hx : -1 < x) : strain x = 1 := by
  simp [strain, w_unit (domain_real hx) rfl]

private lemma P_real (ht : t ∈ domain) (hi : t.im = 0) : (P t).im = 0 :=
  (norm_frac (.inr (right ht))).mp (by rw [back ht, norm_pow, w_unit ht hi, one_pow])

lemma g_real (ht : t ∈ domain) (hi : t.im = 0) : (g t).im = 0 := by
  rw [gP, mul_im, P_real ht hi]
  norm_num

lemma g_zero : (g 0).re = K := by
  have h := residual domain_zero rfl
  have hp := right domain_zero
  have r : 0 < 3 + Real.sqrt 3 * (P 0).re := by positivity
  rw [P_real domain_zero rfl] at h
  norm_num [r.ne'] at h
  rw [gP, mul_re, eq_div_iff (by positivity)]
  norm_num
  linarith

lemma increasing : StrictMonoOn (fun x : ℝ => (g x).re) (Ioi (-1)) := by
  let f (x : ℝ) := (g x).re
  have hc : ContinuousOn f (Ioi (-1)) :=
    continuous_re.comp_continuousOn (analytic_g.continuousOn.comp
      continuous_ofReal.continuousOn (fun _ hx => domain_real hx))
  have hi : InjOn f (Ioi (-1)) := by
    intro x hx y hy e
    have dx := domain_real hx
    have dy := domain_real hy
    apply ofReal_injective
    apply extG_inj (subset_closure dx) (subset_closure dy)
    rw [extG_eq dx, extG_eq dy]
    exact Complex.ext e ((g_real dx rfl).trans (g_real dy rfl).symm)
  let a : Ioi (-1:ℝ) := ⟨-1/2, by rw [mem_Ioi]; norm_num⟩
  let b : Ioi (-1:ℝ) := ⟨0, by rw [mem_Ioi]; norm_num⟩
  let : Inhabited (Ioi (-1:ℝ)) := ⟨a⟩
  rcases hc.domRestrict.strictMono_of_inj hi.injective with h|h
  · exact _root_.strictMono_domRestrict.mp h
  · have hle := (left (domain_real a.prop) (by rw [ofReal_re]; norm_num [a])).1
    have he : f b < f a := h (show a < b from (by norm_num [a, b] : a.val < b.val))
    have e : f b = K := by simpa [f,b] using g_zero
    exact False.elim (hle.not_gt (e ▸ he))

lemma near_axis (ht : t ∈ domain) (hx : 0 ≤ x) :
    K ≤ (g t).re + 20/3 * dist (x:ℂ) t := by
  have hx' : -1 < x := by linarith
  have h : (g ((0:ℝ):ℂ)).re ≤ (g x).re :=
    increasing.monotoneOn (mem_Ioi.mpr (by norm_num)) hx' hx
  have d := stretch (domain_real hx') ht
  rw [strain_real hx', mul_one, dist_eq_norm] at d
  rw [ofReal_zero, g_zero] at h
  have r := re_le_norm (g x - g t)
  rw [sub_re] at r
  linarith

lemma growth (ht : t ∈ domain) : ‖g t‖ ≤ 1 + 20/3 * ‖t‖ := by
  have d := stretch domain_zero ht
  have s : strain 0 = 1 := by simpa using strain_real (by norm_num : (-1:ℝ) < 0)
  rw [s, dist_zero_left, dist_comm] at d
  have h := dist_triangle (g t) (g 0) 0
  rw [dist_zero_right, dist_zero_right] at h
  linarith [(left domain_zero le_rfl).2]

end RealAxis

end Axis

/-! ## Expansion at infinity with explicit remainder -/

section Expansion

variable {b t : ℂ}

private lemma expansion_alg (hb : b ∈ quad) :
    psi (b^3)^2 * (psi (b^3) * (2/3 * psi (b^2) - psi (b^3)) - 5/27) *
      (27 * tri b 1 ^ 4) =
    -(4 * (1+b^3)^2 * (b^2+4*b+1)) := by
  let r (p : ℂ) := (1+p)/(1-p)
  calc
    _ = I^2 * r (b^3)^2 *
        (I^2 * r (b^3) * (2/3 * r (b^2) - r (b^3)) - 5/27) *
        (27 * tri b 1 ^ 4) := by
          have e (p) : psi p = I * r p := mul_div_assoc ..
          rw [e, e]
          ring
    _ = _ := by
      rw [I_sq]
      unfold r tri
      field_simp [psi_denom (cube_sector hb), psi_denom (sq_sector hb)]
      ring

lemma expansion (ht : t ∈ domain) :
    ‖t‖^2 * ‖t * (g t - t) - 5/27‖ ≤ 9 := by
  let b := w t
  let m := max ‖b‖ 1
  have hm : 1 ≤ m := le_max_right ..
  have hbm : ‖b‖ ≤ m := le_max_left ..
  have h₁ : ‖1+b^3‖ ≤ 2*m^3 := by
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_pow, two_mul]
    exact add_le_add (one_le_pow₀ hm) (by gcongr)
  have h₂ : ‖b^2+4*b+1‖ ≤ 6*m^2 := by
    apply norm_add₃_le.trans
    rw [norm_pow, norm_mul, norm_one, Complex.norm_ofNat]
    nlinarith [norm_nonneg b]
  have e := expansion_alg (w_quad ht)
  rw [t_of_w ht, ← g_psi] at e
  have htri := tri_one (w_quad ht)
  have hp : 0 < ‖tri b 1‖ :=
    lt_of_lt_of_le (show 0 < 0.8*m^2 by positivity) htri
  apply le_of_mul_le_mul_right _ (show 0 < 27 * ‖tri b 1‖^4 by positivity)
  calc
    _ = 4 * ‖1+b^3‖^2 * ‖b^2+4*b+1‖ := by
      simpa only [norm_mul, norm_pow, Complex.norm_ofNat, norm_neg] using congrArg norm e
    _ ≤ 4 * (2*m^3)^2 * (6*m^2) := by gcongr
    _ ≤ 9 * (27 * (0.8*m^2)^4) := by linarith [show 0 ≤ m^8 by positivity]
    _ ≤ _ := by gcongr

lemma effective (ht : t ∈ domain) (hr : 100 ≤ ‖t‖) :
    ‖t * (g t - t) - 5/27‖ < 1/1000 := by
  by_contra! h
  exact (not_le_of_gt (by norm_num : (9:ℝ) < 100^2 * (1/1000)))
    ((show _ ≤ _ by gcongr).trans (expansion ht))

lemma outer (ht : t ∈ domain) (hr : 100 ≤ ‖t‖) : ‖t‖ * ‖g t - t‖ ≤ 1 := by
  rw [← norm_mul]
  have h := norm_add_le (t * (g t - t) - 5/27) (5/27)
  rw [sub_add_cancel, norm_div, Complex.norm_ofNat, Complex.norm_ofNat] at h
  linarith [effective ht hr]

open scoped ComplexConjugate

lemma wedge (hr₁ : 100 ≤ t.re) (hi : |t.im| ≤ 4*t.re) :
    0.0105 ≤ t.re * ((g t).re - t.re) := by
  have hr : 0 < t.re := by linarith
  have ht := effective (.inr hr) (hr₁.trans (re_le_norm t))
  have hn : ‖t‖ ≤ 5*t.re := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos hr]
    linarith
  have h2 : ‖t‖^2 ≤ 17 * t.re^2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    have him := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at him
    linarith
  have h : - (5*t.re * (1/1000)) ≤ (conj t * (t * (g t-t) - 5/27)).re := by
    apply (abs_le.mp _).1
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul hn ht.le (norm_nonneg _) (by positivity)
  have e : (5:ℂ)/27 = (5/27 : ℝ) := by norm_num
  rw [mul_sub, ← mul_assoc, conj_mul', ← ofReal_pow, e,
    sub_re, re_ofReal_mul, mul_re, conj_re, ofReal_re, ofReal_im, sub_re] at h
  have k : 0.18 * t.re ≤ ‖t‖^2 * ((g t).re - t.re) := by linarith
  have hp := hr.trans_le (re_le_norm t)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith [mul_le_mul_of_nonneg_right k hr.le, sq_nonneg t.re]

end Expansion

/-! ## Global Lipschitz cutoff -/

section Mask

variable {t x y : ℂ} {h : ℝ}

private lemma mask_lip (hh : 1000 ≤ h) (x y : ℂ) :
    |mask h x - mask h y| ≤ 8*h^2 * dist x y := by
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]; positivity
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]; positivity
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    exact clear_lip ..
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    apply le_trans _ (le_mul_of_one_le_left dist_nonneg (show 1 ≤ 8*h^2 by nlinarith))
    rw [dist_eq_norm]
    exact abs_norm_sub_norm_le x y

lemma mask_nn (h : ℝ) (t : ℂ) : 0 ≤ mask h t := le_max_left ..

lemma mask_le (h : ℝ) (t : ℂ) : mask h t ≤ 1 :=
  max_le zero_le_one (min_le_left ..)

private lemma mask_norm (h : ℝ) (t : ℂ) : ‖(mask h t:ℂ)‖ ≤ 1 := by
  simpa [abs_of_nonneg (mask_nn h t)] using mask_le h t

private lemma masked_le (h : ℝ) (t : ℂ) : ‖masked h t‖ ≤ ‖g t‖ := by
  rw [masked, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mask_norm ..)

private lemma good (hh : 1000 ≤ h) (ht : mask h t ≠ 0) :
    t ∈ domain ∧ strain t ≤ h ∧ ‖g t‖ ≤ 41*h^2 := by
  have hp := lt_of_le_of_ne (mask_nn h t) (Ne.symm ht)
  rw [mask, lt_max_iff] at hp
  obtain ⟨hc,hn⟩ := lt_min_iff.mp (lt_min_iff.mp (hp.resolve_left (lt_irrefl _))).2
  have hl : 1 ≤ 8*h^2 := by nlinarith
  have hd : 1/(8*h^2) ≤ clear t := by rw [div_le_iff₀ (by positivity)]; linarith
  have ht' := clear_pos.mp (lt_of_lt_of_le (by positivity) hd)
  refine ⟨ht', ?_, (growth ht').trans (by nlinarith)⟩
  have e := strain_clear (by positivity)
    (one_div_le_one_div_of_le (by norm_num) hl |>.trans (by norm_num)) hd
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at e
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg h)]

private lemma lip_aux (hh : 1000 ≤ h) (hx : mask h x ≠ 0) (y : ℂ) :
    dist (masked h x) (masked h y) ≤ h^5 * dist x y := by
  have hg := good hh hx
  have e : ‖(mask h y:ℂ)‖ * dist (g x) (g y) ≤ (20/3*h) * dist x y := by
    by_cases hy : mask h y = 0
    · rw [hy, ofReal_zero, norm_zero, zero_mul]; positivity
    apply (mul_le_of_le_one_left dist_nonneg (mask_norm h y)).trans
    apply (stretch hg.1 (good hh hy).1).trans
    gcongr
    exact hg.2.1
  apply (dist_triangle (masked h x) (mask h y * g x) (masked h y)).trans
  rw [masked, masked, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
    ← sub_mul, norm_mul, ← dist_eq_norm (g x), ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (8*h^2 * dist x y) * (41*h^2) + (20/3*h) * dist x y := add_le_add
      (mul_le_mul (mask_lip hh x y) hg.2.2 (by positivity) (by positivity)) e
    _ = (328*h^4 + 20/3*h) * dist x y := by ring
    _ ≤ _ := by
      gcongr
      have : h ≤ h^4 := le_self_pow₀ (by linarith) (by decide)
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ h^4 by positivity)]

lemma masked_lip (hh : 1000 ≤ h) (x y : ℂ) :
    dist (masked h x) (masked h y) ≤ h^5 * dist x y := by
  by_cases hx : mask h x ≠ 0
  · exact lip_aux hh hx y
  by_cases hy : mask h y ≠ 0
  · rw [dist_comm, dist_comm x]; exact lip_aux hh hy x
  rw [masked, masked, not_ne_iff.mp hx, not_ne_iff.mp hy, ofReal_zero,
    zero_mul, zero_mul, dist_self]
  positivity

lemma masked_bd (hh : 1000 ≤ h) (t : ℂ) :
    0 ≤ (masked h t).re ∧ ‖masked h t‖ ≤ 41*h^2 ∧ ‖masked h t‖ ≤ 1 + 20/3 * ‖t‖ := by
  by_cases hx : mask h t = 0
  · rw [masked, hx, ofReal_zero, zero_mul, zero_re, norm_zero]
    exact ⟨le_rfl, by positivity, by positivity⟩
  have hg := good hh hx
  refine ⟨?_, (masked_le ..).trans hg.2.2, (masked_le ..).trans (growth hg.1)⟩
  rw [masked, re_ofReal_mul]
  exact mul_nonneg (mask_nn ..) (g_pos hg.1).le

lemma masked_left (hh : 1000 ≤ h) (ht : t.re ≤ 0) :
    (masked h t).re ≤ 2/(3*Real.sqrt 3) ∧ ‖masked h t‖ ≤ 1 := by
  by_cases hx : mask h t = 0
  · rw [masked, hx, ofReal_zero, zero_mul, zero_re, norm_zero]
    exact ⟨by positivity, zero_le_one⟩
  have hm := (good hh hx).1
  have hl := left hm ht
  refine ⟨le_trans ?_ hl.1, (masked_le ..).trans (hl.2.trans (by norm_num))⟩
  rw [masked, re_ofReal_mul]
  exact mul_le_of_le_one_left (g_pos hm).le (mask_le ..)

lemma flat (hh : 1000 ≤ h) (hc : 2 < 8*h^2 * clear t) (hn : ‖t‖ ≤ 4*h^2) :
    t ∈ domain ∧ masked h =ᶠ[𝓝 t] g := by
  have hpos : 0 < 8*h^2 := by positivity
  refine ⟨clear_pos.mp (pos_of_mul_pos_right (by linarith) hpos.le), ?_⟩
  have he : ‖t‖ < 6*h^2-1 := by nlinarith
  have hc' : ContinuousAt (fun t => 8*h^2 * clear t) t := by unfold clear; fun_prop
  filter_upwards [hc'.eventually (lt_mem_nhds hc),
    (continuous_norm.tendsto t).eventually (gt_mem_nhds he)] with x hx hx'
  change 2 < 8*h^2 * clear x at hx
  change ‖x‖ < 6*h^2-1 at hx'
  rw [masked, mask, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one,
    ofReal_one, one_mul]

lemma chart_dist (hh : 1 < h) (x y : ℂ) : dist (chart h x) (chart h y) = dist x y / (h-1) := by
  rw [dist_eq_norm, chart, chart, ← sub_div, sub_sub_sub_cancel_right,
    norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), dist_eq_norm]

lemma rawV_lip (H N : ℕ) (x y : ℂ) :
    dist (rawV H N x) (rawV H N y) ≤ (H:ℝ)^7 * dist x y := by
  by_cases e : 1000 ≤ H ∧ 2 ≤ N ∧ N ≤ H^2
  swap
  · rw [rawV, rawV, _root_.ite_eq_right e, _root_.ite_eq_right e, dist_self]; positivity
  have hm : (1000:ℝ) ≤ H := by exact_mod_cast e.1
  have hn : (2:ℝ) ≤ N := by exact_mod_cast e.2.1
  have hu : (N:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast e.2.2
  have hr : 0 < (H:ℝ)-1 := by linarith
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  rw [rawV, rawV, _root_.ite_eq_left e, _root_.ite_eq_left e, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left (masked_lip hm _ _) (by positivity)).trans
  rw [chart_dist (by linarith)]
  have lb : Real.log N ≤ (H:ℝ)^2 := (Real.log_le_self (by positivity)).trans hu
  calc
    _ = (H:ℝ)^5 * Real.log N * dist x y := by field_simp
    _ ≤ _ := by rw [show (H:ℝ)^7 = (H:ℝ)^5 * (H:ℝ)^2 by ring]; gcongr

end Mask

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart
