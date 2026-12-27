module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart.Geometry

/-!
# Hölder and separation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart

open Complex Filter Set
open scoped Real Topology

/-! ## Distortion of the conformal map -/

section Distortion

def L (b : ℂ) := b + (1+b)⁻¹

def tri (a b : ℂ) := a^2 + a*b + b^2

variable {a b x y : ℂ}

lemma add_big (ha : a ∈ quad) : 1 ≤ ‖1+a‖ :=
  le_trans (by simp [(re_pos ha).le]) (re_le_norm (1+a))

lemma L_denom (ha : a ∈ quad) : 1+a ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (add_big ha))

lemma g_alt (hx : x ∈ domain) : g x = 2/3 * (L (w x)*(x+I) - I) := by
  rw [g_psi]
  conv_rhs => rw [show x+I = psi (w x ^ 3)+I by rw [t_of_w hx]]
  have ha := w_quad hx
  unfold L psi
  field_simp [psi_denom (sq_sector ha), psi_denom (cube_sector ha), L_denom ha]
  ring

private lemma gap_alg (ha : a ∈ quad) (hb : b ∈ quad) :
    (psi (a^2) - psi (b^2)) * tri a b =
      (psi (a^3) - psi (b^3)) * (a+b) * L a * L b := by
  unfold L psi tri
  field_simp [psi_denom (sq_sector ha), psi_denom (cube_sector ha), L_denom ha,
    psi_denom (sq_sector hb), psi_denom (cube_sector hb), L_denom hb]
  ring

private lemma gap (hx : x ∈ domain) (hy : y ∈ domain) :
    dist (g x) (g y) * ‖tri (w x) (w y)‖ =
      2/3 * (dist x y * ‖w x+w y‖ * ‖L (w x)‖ * ‖L (w y)‖) := by
  rw [g_psi, g_psi, dist_eq_norm, ← norm_mul, ← mul_sub, mul_assoc,
    gap_alg (w_quad hx) (w_quad hy), t_of_w hx, t_of_w hy, dist_eq_norm]
  simp only [norm_mul, norm_div, Complex.norm_ofNat]

private def dot (a b : ℂ) := a.re*b.re + a.im*b.im

private lemma dot_nonneg (ha : a ∈ quad) (hb : b ∈ quad) : 0 ≤ dot a b :=
  add_nonneg (mul_nonneg ha.1.le hb.1.le)
    (mul_nonneg_of_nonpos_of_nonpos ha.2.le hb.2.le)

private lemma tri_self (h : 0 ≤ dot a b) : 0.8 * ‖a‖^2 ≤ ‖tri a b‖ := by
  have e : ‖tri a b‖^2 =
      (‖b‖^2-‖a‖^2/2)^2 + 3/4 * (‖a‖^2)^2 +
        4*dot a b ^2 + 2*dot a b*(‖a‖^2+‖b‖^2) := by
    simp only [← normSq_eq_norm_sq]
    simp [tri, dot, normSq_apply, pow_two]
    ring
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [e]
  nlinarith [sq_nonneg (‖b‖^2-‖a‖^2/2)]

private lemma tri_low (h : 0 ≤ dot a b) :
    0.8 * (max ‖a‖ ‖b‖)^2 ≤ ‖tri a b‖ := by
  rcases le_total ‖b‖ ‖a‖ with l|l
  · rw [max_eq_left l]; exact tri_self h
  rw [max_eq_right l, show tri a b = tri b a by unfold tri; ring]
  apply tri_self
  rwa [show dot b a = dot a b by unfold dot; ring]

lemma tri_one (ha : a ∈ quad) : 0.8 * (max ‖a‖ 1)^2 ≤ ‖tri a 1‖ := by
  simpa only [norm_one] using tri_low (show 0 ≤ dot a 1 by simpa [dot] using ha.1.le)

private lemma L_low (ha : a ∈ quad) : 0.4 * max ‖a‖ 1 ≤ ‖L a‖ := by
  have e : L a * (1+a) = tri a 1 := by
    rw [L, add_mul, inv_mul_cancel₀ (L_denom ha)]
    unfold tri
    ring
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (L_denom ha))
  rw [← norm_mul, e]
  refine le_trans ?_ (tri_one ha)
  have h := norm_add_le 1 a
  rw [norm_one] at h
  calc
    _ ≤ 0.4 * max ‖a‖ 1 * (2 * max ‖a‖ 1) := by
      gcongr
      linarith [le_max_left ‖a‖ 1, le_max_right ‖a‖ 1]
    _ = _ := by ring

lemma separation (hx : x ∈ domain) (hy : y ∈ domain) :
    dist x y ≤ 30 * dist (g x) (g y) := by
  wlog hr : ‖w y‖ ≤ ‖w x‖ generalizing x y
  · rw [dist_comm, dist_comm (g x)]
    exact this hy hx (le_of_not_ge hr)
  let a := w x
  let b := w y
  have ha : a ∈ quad := w_quad hx
  have hb : b ∈ quad := w_quad hy
  have hap : 0 < ‖a‖ := w_pos hx
  have hadd : ‖a‖ ≤ ‖a+b‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im]
    have h := dot_nonneg ha hb
    unfold dot at h
    linarith [sq_nonneg b.re, sq_nonneg b.im]
  have hup : ‖tri a b‖ ≤ 3.2 * ‖a‖^2 := calc
    _ ≤ ‖a^2‖ + ‖a*b‖ + ‖b^2‖ := norm_add₃_le
    _ ≤ ‖a‖^2 + ‖a‖*‖a‖ + ‖a‖^2 := by
      rw [norm_mul, norm_pow, norm_pow]
      gcongr
    _ ≤ _ := by nlinarith
  apply le_of_mul_le_mul_right _ (show 0 < 3.2 * ‖a‖^2 by positivity)
  calc
    _ = 30 * (2/3 * (dist x y * ‖a‖ * (0.4*‖a‖) * (0.4*1))) := by ring
    _ ≤ 30 * (2/3 * (dist x y * ‖a+b‖ * ‖L a‖ * ‖L b‖)) := by
      gcongr
      · exact le_trans (by gcongr; exact le_max_left ..) (L_low ha)
      · exact le_trans (by gcongr; exact le_max_right ..) (L_low hb)
    _ ≤ _ := by
      rw [← gap hx hy, ← mul_assoc]
      gcongr

private lemma L_high (ha : a ∈ quad) : ‖L a‖ ≤ ‖a‖ + 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv]
  gcongr
  exact inv_le_one_of_one_le₀ (add_big ha)

def strain (x : ℂ) := max ‖w x‖ ‖w x‖⁻¹

lemma strain_one (hx : x ∈ domain) : 1 ≤ strain x := by
  rcases le_total 1 ‖w x‖ with h|h
  · exact le_max_of_le_left h
  exact le_max_of_le_right ((one_le_inv₀ (w_pos hx)).mpr h)

lemma stretch (hx : x ∈ domain) (hy : y ∈ domain) :
    dist (g x) (g y) ≤ 20/3 * strain x * dist x y := by
  let a := w x
  let b := w y
  have ha : a ∈ quad := w_quad hx
  have hb : b ∈ quad := w_quad hy
  have hap : 0 < ‖a‖ := w_pos hx
  let m := max ‖a‖ ‖b‖
  have ra : ‖a‖ ≤ m := le_max_left ..
  have rb : ‖b‖ ≤ m := le_max_right ..
  have hf : ‖L a‖ * ‖L b‖ ≤ 4 * strain x * m := by
    calc
      _ ≤ (‖a‖+1)*(m+1) :=
        mul_le_mul (L_high ha) ((L_high hb).trans (by gcongr))
          (by positivity) (by positivity)
      _ ≤ _ := by
        have hi : 1 ≤ strain x * ‖a‖ :=
          (inv_le_iff_one_le_mul₀ hap).mp (le_max_right ..)
        have hu : ‖a‖ ≤ strain x := le_max_left ..
        nlinarith [strain_one hx]
  apply le_of_mul_le_mul_right _ (show 0 < 0.8*m^2 by positivity)
  calc
    _ ≤ dist (g x) (g y) * ‖tri (w x) (w y)‖ := by
      gcongr
      exact tri_low (dot_nonneg ha hb)
    _ ≤ 2/3 * (dist x y * (2*m) * (4 * strain x * m)) := by
      rw [gap hx hy, mul_assoc (_ * _) ‖L _‖]
      gcongr
      change ‖a+b‖ ≤ 2*m
      linarith [norm_add_le a b]
    _ = _ := by ring

end Distortion

/-! ## Boundary extension and Hölder estimate -/

section Holder

variable {x y : ℂ}

private lemma sep : dist I (-I) = 2 := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_mul, norm_mul]
  simp

lemma strain_cube (hx : x ∈ domain) {d : ℝ} (hd : d ≤ 1)
    (hl : d ≤ 2 * dist x (-I)) (hr : d ≤ 2 * dist x I) :
    strain x ^ 3 * d ≤ 5 := by
  have h : ‖w x‖^3 * dist x (-I) = dist x I := by
    rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add, cross_norm hx]
  by_cases h0 : d ≤ 0
  · have := strain_one hx
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0) (by norm_num)
  push Not at h0
  have hi : 0 < dist x I := by linarith
  have hn : 0 < dist x (-I) := by linarith
  unfold strain
  rcases max_choice ‖w x‖ ‖w x‖⁻¹ with e|e <;> rw [e]
  · apply le_of_mul_le_mul_right _ hn
    rw [mul_right_comm, h]
    have a := dist_triangle x (-I) I
    rw [dist_comm (-I), sep] at a
    nlinarith
  · have h' : ‖w x‖⁻¹^3 * dist x I = dist x (-I) := by
      rw [←h, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (w_pos hx).ne')]
    apply le_of_mul_le_mul_right _ hi
    rw [mul_right_comm, h']
    have a := dist_triangle x I (-I)
    rw [sep] at a
    nlinarith

private lemma endpoint (h : dist x y ≤ 1) :
    (dist x y ≤ 2*dist x (-I) ∧ dist x y ≤ 2*dist x I) ∨
    (dist x y ≤ 2*dist y (-I) ∧ dist x y ≤ 2*dist y I) := by
  have a := dist_triangle x (-I) y
  have b := dist_triangle x I y
  have c := dist_triangle I x (-I)
  rw [dist_comm (-I)] at a
  rw [dist_comm I] at b
  rw [sep, dist_comm I] at c
  have d := dist_triangle x y I
  have e := dist_triangle x y (-I)
  grind

private lemma holder_aux (hx : x ∈ domain) (hy : y ∈ domain) (h : dist x y ≤ 1) :
    dist (g x) (g y) ^ 3 ≤ 1500 * dist x y ^ 2 := by
  wlog hp : dist x y ≤ 2*dist x (-I) ∧ dist x y ≤ 2*dist x I generalizing x y
  · rw [dist_comm, dist_comm x]
    apply this hy hx (by rwa [dist_comm])
    rw [dist_comm y x]
    exact (endpoint h).resolve_left hp
  calc
    _ ≤ (20/3 * strain x * dist x y)^3 := by gcongr; exact stretch hx hy
    _ = (20/3)^3 * (strain x ^ 3 * dist x y) * dist x y ^ 2 := by ring
    _ ≤ _ := by
      gcongr
      linarith [strain_cube hx h hp.1 hp.2]

def extG (x : ℂ) : ℂ := limUnder (𝓝[domain] x) g

private lemma tendsto_extG (hx : x ∈ closure domain) :
    Tendsto g (𝓝[domain] x) (𝓝 (extG x)) := by
  apply Cauchy.le_nhds_lim
  rw [cauchy_map_iff, Metric.uniformity_basis_dist.tendsto_right_iff]
  refine ⟨mem_closure_iff_nhdsWithin_neBot.mp hx, fun ε hε => ?_⟩
  have ⟨h₁,e₁⟩ := tendsto_nhdsWithin_iff.mp
    (tendsto_fst (f := 𝓝[domain] x) (g := 𝓝[domain] x))
  have ⟨h₂,e₂⟩ := tendsto_nhdsWithin_iff.mp
    (tendsto_snd (f := 𝓝[domain] x) (g := 𝓝[domain] x))
  have d := h₁.dist h₂
  filter_upwards [e₁, e₂, d.eventually_le_const (by simp : dist x x < 1),
    ((d.pow 2).const_mul 1500).eventually (gt_mem_nhds
      (show _ < ε^3 by rw [dist_self]; simpa using pow_pos hε 3))]
    with p a b h hd
  exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    ((holder_aux a b h).trans_lt hd)

lemma extG_eq (hx : x ∈ domain) : extG x = g x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hx)
  exact tendsto_nhds_unique (tendsto_extG (subset_closure hx))
    (analytic_g x hx).continuousAt.continuousWithinAt

lemma extG_bounds (hx : x ∈ closure domain) (hy : y ∈ closure domain) :
    dist x y ≤ 30 * dist (extG x) (extG y) ∧
    (dist x y < 1 → dist (extG x) (extG y) ^ 3 ≤ 1500 * dist x y ^ 2) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have := mem_closure_iff_nhdsWithin_neBot.mp hy
  have ⟨h₁,e₁⟩ := tendsto_nhdsWithin_iff.mp
    (tendsto_fst (f := 𝓝[domain] x) (g := 𝓝[domain] y))
  have ⟨h₂,e₂⟩ := tendsto_nhdsWithin_iff.mp
    (tendsto_snd (f := 𝓝[domain] x) (g := 𝓝[domain] y))
  have d := h₁.dist h₂
  have e := ((tendsto_extG hx).comp tendsto_fst).dist
    ((tendsto_extG hy).comp tendsto_snd)
  constructor
  · refine le_of_tendsto_of_tendsto d (e.const_mul 30) ?_
    filter_upwards [e₁,e₂] with _ a b using separation a b
  · intro h
    refine le_of_tendsto_of_tendsto (e.pow 3) ((d.pow 2).const_mul 1500) ?_
    filter_upwards [e₁,e₂,d.eventually_le_const h] with _ a b hab using holder_aux a b hab

lemma extG_cont : ContinuousOn extG (closure domain) := by
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have d : Tendsto (fun y => dist y x) (𝓝[closure domain] x) (𝓝 0) :=
    dist_self x ▸ (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).dist tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin, d.eventually (gt_mem_nhds zero_lt_one),
    ((d.pow 2).const_mul 1500).eventually (gt_mem_nhds
      (show _ < ε^3 by simpa using pow_pos hε 3))]
    with y hy h hd
  exact (Odd.strictMono_pow (by decide : Odd 3)).lt_iff_lt.mp
    (((extG_bounds hy hx).2 h).trans_lt hd)

lemma extG_inj : InjOn extG (closure domain) := by
  intro x hx y hy h
  simpa [h] using (extG_bounds hx hy).1

lemma boundary (hx : x ∈ closure domain) (hs : x ∉ domain) : (extG x).re = 0 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨y,hy,e⟩ := surj_g h
    exact hs (extG_inj (subset_closure hy) hx ((extG_eq hy).trans e) ▸ hy)
  · have := mem_closure_iff_nhdsWithin_neBot.mp hx
    apply ge_of_tendsto ((continuous_re.tendsto _).comp (tendsto_extG hx))
    filter_upwards [self_mem_nhdsWithin] with _ a using (g_pos a).le

end Holder

/-! ## Estimate near finite boundary -/

section Rim

variable {t : ℂ} {d : ℝ}

lemma clear_pos : 0 < clear t ↔ t ∈ domain := by
  rw [clear, lt_max_iff, sub_pos]
  rfl

lemma clear_lip (x y : ℂ) : |clear x - clear y| ≤ dist x y := by
  rw [dist_eq_norm]
  apply (abs_max_sub_max_le_max ..).trans
  refine max_le ?_ (by simpa using abs_re_le_norm (x-y))
  simpa [abs_sub_comm ‖x‖ ‖y‖] using abs_norm_sub_norm_le x y

lemma strain_clear (hd : 0 < d) (hd₁ : d ≤ 1) (hc : d ≤ clear t) :
    strain t ^ 3 * d ≤ 5 := by
  apply strain_cube (clear_pos.mp (hd.trans_le hc)) hd₁
  · have h := (abs_le.mp (clear_lip t (-I))).2
    rw [show clear (-I) = 0 by simp [clear]] at h
    linarith
  · have h := (abs_le.mp (clear_lip t I)).2
    rw [show clear I = 0 by simp [clear]] at h
    linarith

private lemma outside (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hc : clear t ≤ d) :
    (Metric.closedBall t (8*d) ∩ domainᶜ).Nonempty := by
  have ⟨hn,hr⟩ := max_le_iff.mp hc
  obtain ⟨u, hu, he⟩ : ∃ u : ℝ, |u| = 4*d ∧ t.im*u = |t.im| * (4*d) := by
    have a : |4*d| = 4*d := abs_of_nonneg (by positivity)
    rcases le_total 0 t.im with h|h
    · exact ⟨_, a, by rw [abs_of_nonneg h]⟩
    · exact ⟨-(4*d), by rwa [abs_neg], by rw [abs_of_nonpos h, neg_mul, mul_neg]⟩
  let v : ℂ := ⟨-(4*d),u⟩
  refine ⟨t+v, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    apply (norm_le_abs_re_add_abs_im _).trans
    change |-(4*d)| + |u| ≤ _
    rw [hu, abs_neg, abs_of_nonneg (by positivity)]
    linarith
  · refine not_or.mpr ⟨not_lt.mpr ?_, not_lt.mpr ?_⟩
    · have hm : 1 - 3*d ≤ |t.im| - t.re := by
        have : |t.re| ≤ 2*d - t.re := abs_le.mpr (by constructor <;> linarith)
        linarith [norm_le_abs_re_add_abs_im t]
      have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr hd₁)
        (show 1-d ≤ ‖t‖ by linarith) 2
      have h₂ : u^2 = (4*d)^2 := by rw [← sq_abs u, hu]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [← normSq_eq_norm_sq, normSq_apply] at h₁ ⊢
      simp only [v, add_re, add_im]
      linarith [mul_le_mul_of_nonneg_left hm hd, sq_nonneg d]
    · change t.re + -(4*d) ≤ 0
      linarith

lemma rim (ht : t ∈ domain) (hc : clear t ≤ d) (hd : d < 1/8) :
    (g t).re ^ 3 ≤ 96000 * d ^ 2 := by
  have hp := ((clear_pos.mpr ht).trans_le hc).le
  have pre := (convex_closedBall t (8*d)).isPreconnected
  obtain ⟨y,hyt,hy,ho⟩ := isPreconnected_closed_iff.mp pre
    (closure domain) domainᶜ isClosed_closure isOpen_domain.isClosed_compl
    (fun x _ => by
      by_cases h : x ∈ domain
      · exact .inl (subset_closure h)
      · exact .inr h)
    ⟨t, Metric.mem_closedBall_self (by positivity), subset_closure ht⟩
    (outside hp (by linarith) hc)
  rw [Metric.mem_closedBall, dist_comm] at hyt
  calc
    _ ≤ dist (extG t) (extG y) ^ 3 := by
      refine (Odd.strictMono_pow (by decide : Odd 3)).monotone ?_
      simpa [dist_eq_norm, boundary hy ho, extG_eq ht] using re_le_norm (extG t - extG y)
    _ ≤ 1500 * dist t y ^ 2 :=
      (extG_bounds (subset_closure ht) hy).2 (by linarith)
    _ ≤ 1500 * (8*d)^2 := by gcongr
    _ = _ := by ring

end Rim

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Chart
