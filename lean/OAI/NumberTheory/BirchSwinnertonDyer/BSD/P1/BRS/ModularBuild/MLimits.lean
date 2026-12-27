module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.ModularBuild.MGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.ModularBuild.MLambda

/-!
# Limits in the fundamental region

For BRS. Exponential and power scaling in straightened arc coordinates.
Limit profiles along ultrafilters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

namespace ModularBuild

open Complex Set Filter Function.Periodic
open scoped Real Topology ComplexConjugate

variable {z : ℂ}

/-- Exponential scale. -/
def g (z : ℂ) := rexp (-π/8 * Y z)

/-- Polynomial scale. -/
def v (z : ℂ) := √(1 + Y z)

/-- Renormalized modular quantities. -/
def nA (z : ℂ) := A z / (v z * (g z : ℂ)) ^ 4
def nL (z : ℂ) := (1 - 2 * mlam z) * (g z : ℂ)^4
def nJ (z : ℂ) := j z * (g z : ℂ)^8

lemma g_pos (z : ℂ) : 0 < g z := Real.exp_pos _

lemma v_ge (z : ℂ) : 1 ≤ v z := Real.one_le_sqrt.mpr (by linarith [Y_nonneg z])
lemma v_pos (z : ℂ) : 0 < v z := zero_lt_one.trans_le (v_ge z)

lemma v_sq (z : ℂ) : v z ^ 2 = 1 + Y z := Real.sq_sqrt (by linarith [Y_nonneg z])

variable {ι : Type}

/-- Possible limits of X, g, nJ. -/
structure Profile (F : Ultrafilter ι) (x : ι → ℂ) (a b : ℝ) (c : ℂ) : Prop where
  real : Tendsto (fun i => X (x i)) F (𝓝 a)
  scale : Tendsto (fun i => g (x i)) F (𝓝 b)
  value : Tendsto (fun i => nJ (x i)) F (𝓝 c)
  theta : ∃ d, Tendsto (fun i => nA (x i)) F (𝓝 d)
  lam : ∃ e, Tendsto (fun i => nL (x i)) F (𝓝 e)
  high : c = 0 → a = -2 ∧ b ≠ 0 ∧ Tendsto x F atI
  edge : b = 0 → a ∈ Icc (-1) 0 ∧ ‖c‖ = 1/4096 ∧ c.re = Real.cos (π*a) / 4096
  finite : b ≠ 0 → c ≠ 0 →
    ∃ z, Region z ∧ X z = a ∧ j z * (b : ℂ)^8 = c ∧ Tendsto x F (𝓝 z)

variable {F : Ultrafilter ι} {x : ι → ℂ}

private lemma profile_regular {t : ℂ} {d e c : ℂ}
    (ht : Tendsto (fun i => tau (x i)) F (𝓝 t))
    (hd : Tendsto (fun i => A (x i)) F (𝓝 d))
    (he : Tendsto (fun i => mlam (x i)) F (𝓝 e))
    (hc : Tendsto (fun i => j (x i)) F (𝓝 c))
    (high : c = 0 → t = -2 ∧ Tendsto x F atI)
    (finite : c ≠ 0 → ∃ z, Region z ∧ X z = t.re ∧ j z = c ∧ Tendsto x F (𝓝 z)) :
    ∃ a b c', Profile F x a b c' := by
  let b := rexp (-π/8 * |t.im|)
  have hb : 0 < b := Real.exp_pos _
  have hy : Tendsto (fun i => Y (x i)) F (𝓝 |t.im|) :=
    (continuous_im.continuousAt.tendsto.comp ht).abs
  have hg : Tendsto (fun i => g (x i)) F (𝓝 b) :=
    (hy.const_mul (-π/8)).rexp
  have hv : Tendsto (fun i => v (x i)) F (𝓝 (√(1 + |t.im|))) :=
    (hy.const_add 1).sqrt
  have hb' := ofReal_ne_zero.mpr hb.ne'
  have hv' : ofReal (√(1 + |t.im|)) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  refine ⟨_, b, _, continuous_re.continuousAt.tendsto.comp ht, hg, hc.mul (hg.ofReal.pow 8),
    ⟨_, hd.div ((hv.ofReal.mul hg.ofReal).pow 4) (by positivity)⟩,
    ⟨_, ((he.const_mul 2).const_sub 1).mul (hg.ofReal.pow 4)⟩, ?_, (hb.ne' · |>.elim), ?_⟩
  · intro h
    obtain ⟨ht', lim⟩ := high ((mul_eq_zero.mp h).resolve_right (by positivity))
    exact ⟨by simp [ht'], hb.ne', lim⟩
  · intro _ h
    obtain ⟨z, hz, hz', he', hl⟩ := finite (left_ne_zero_of_mul h)
    exact ⟨z, hz, hz', by rw [he'], hl⟩

private lemma W_inv (z : ℂ) : S (W z) + 1 = z := by rw [W, S_S, sub_add_cancel]

private lemma mlam_W (hz : 0 < z.im) :
    1 - mlam z = (mlam (W z))⁻¹ := by
  conv_lhs => rw [← W_inv z, mlam_T, mlam_S (W_im hz)]
  simp

private lemma A_W (hz : 0 < z.im) :
    A z = -(W z)^2 * C (W z) := by
  conv_lhs => rw [← W_inv z, A_T, B_S (W_im hz)]

private def phase (z : ℂ) := cexp (π * I / 2 * z)

private lemma phase_W (z : ℂ) :
    phase (W z * 2 - Y z * I) = q (W z) / (g z : ℂ)^4 := by
  unfold phase q g
  push_cast
  rw [← exp_nat_mul, ← exp_sub]
  congr 1
  push_cast
  linear_combination - (π:ℂ) * Y z / 2 * I_sq

private lemma nA_W (hz : 0 < z.im) :
    -((W z / (v z : ℂ)^2)^2) * (C (W z) / q (W z)) * phase (W z * 2 - Y z * I) =
      nA z := by
  rw [nA, A_W hz, phase_W]
  have := q_ne (W z)
  field_simp

private lemma nL_W (hz : 0 < z.im) :
    2 / ((mlam (W z) / q (W z)) * phase (W z * 2 - Y z * I)) - (g z : ℂ)^4 =
      nL z := by
  rw [nL, show mlam z = 1 - (mlam (W z))⁻¹ from by rw [← mlam_W hz]; ring, phase_W]
  have := q_ne (W z)
  have := mlam_ne (W_im hz)
  field_simp; ring

private lemma nJ_nL (z : ℂ) : ((g z : ℂ)^8 - (nL z)^2)/64 = nJ z := by
  unfold nJ nL j
  ring

private lemma W_div_v {d : ℂ}
    (h : Tendsto (fun i => W (x i) * 2 - Y (x i) * I) F (𝓝 d))
    (hy : Tendsto (fun i => Y (x i)) F atTop) :
    Tendsto (fun i => W (x i) / (v (x i) : ℂ)^2) F (𝓝 (I/2)) := by
  have h0 := (hy.atTop_add (tendsto_const_nhds (x := 1))).inv_tendsto_atTop.ofReal
  have lim := ((((h.sub_const I).mul h0).add_const I).div_const 2)
  rw [ofReal_zero, mul_zero, zero_add] at lim
  apply lim.congr
  intro i
  have hn : 1 + (Y (x i) : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + Y (x i) ≠ 0 by linarith [Y_nonneg (x i)])
  rw [← ofReal_pow, v_sq, Pi.inv_apply, add_comm (Y _) 1]
  push_cast
  field_simp; ring

private lemma phase_limit (a : ℝ) :
    ((0 : ℂ)^8 - (2 / (16 * phase (a + 1)))^2) / 64 =
      cexp (-π*I*a) / 4096 := by
  unfold phase
  rw [div_pow, mul_pow, ← exp_nat_mul,
    show (↑(2:ℕ) : ℂ) * (π * I / 2 * ((a:ℂ)+1)) = -(-π*I*a) + π*I by push_cast; ring,
    exp_add, exp_pi_mul_I, exp_neg]
  field_simp; ring

private lemma profile_one (hx : ∀ᶠ i in F, Region (x i)) (h : Tendsto x F (𝓝 1)) :
    ∃ a c, Profile F x a 0 c := by
  obtain ⟨hW, hy, a, ha, hX, hP⟩ := limit_one hx h
  have hw : Tendsto (fun i => W (x i)) F atI := tendsto_comap_iff.mpr hW
  have hg : Tendsto (fun i => g (x i)) F (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (hy.const_mul_atTop_of_neg (show -π / 8 < 0 by linarith [Real.pi_pos]))
  have hg' := hg.ofReal
  rw [ofReal_zero] at hg'
  have hph : Continuous phase := by unfold phase; fun_prop
  have hp := hph.continuousAt.tendsto.comp hP
  have hl : Tendsto (fun i => nL (x i)) F (𝓝 (2 / (16 * phase (a + 1)))) := by
    have lim := ((tendsto_const_nhds (x := 2)).div ((tendsto_mlam_div_q.comp hw).mul hp)
      (mul_ne_zero (by norm_num) (exp_ne_zero _))).sub (hg'.pow 4)
    rw [zero_pow (by decide), sub_zero] at lim
    exact lim.congr' (hx.mono fun _ h => nL_W h.im)
  refine ⟨a, cexp (-π*I*a) / 4096, hX, hg, ?_, ?_, ⟨_, hl⟩, ?_, ?_, fun h => (h rfl).elim⟩
  · rw [← phase_limit]
    exact (((hg'.pow 8).sub (hl.pow 2)).div_const 64).congr fun i => nJ_nL (x i)
  · exact ⟨_, ((((W_div_v hP hy).pow 2).neg.mul (tendsto_C_div_q.comp hw)).mul hp).congr'
      (hx.mono fun _ h => nA_W h.im)⟩
  · exact fun h => False.elim (div_ne_zero (exp_ne_zero _) (by norm_num) h)
  · intro _
    refine ⟨ha, ?_, ?_⟩
    · simp [norm_exp]
    · simp [div_ofNat_re, exp_re]

private lemma profile_neg (hx : ∀ᶠ i in F, Region (x i)) (h : Tendsto x F (𝓝 (-1))) :
    ∃ a c, Profile F x a 0 c := by
  have hy : ∀ᶠ i in F, Region (-conj (x i)) := by
    filter_upwards [hx] with i hi
    exact ⟨by simpa using hi.im, by simpa using hi.re, by simpa using hi.one⟩
  obtain ⟨a, c, p⟩ := profile_one hy (by simpa using h.star.neg)
  have ht (z : ℂ) : tau (-conj z) = conj (tau z) := by simp [tau, map_ofNat]
  have hg (z : ℂ) : g (-conj z) = g z := by simp [g, Y, ht]
  have hv (z : ℂ) : v (-conj z) = v z := by simp [v, Y, ht]
  obtain ⟨d, hd⟩ := p.theta
  obtain ⟨e, he⟩ := p.lam
  refine ⟨a, conj c, ?_, ?_, ?_, ⟨conj d, ?_⟩, ⟨conj e, ?_⟩, ?_, ?_, fun h => (h rfl).elim⟩
  · simpa [X, ht] using p.real
  · simpa [hg] using p.scale
  · simpa [nJ, j, mlam_conj, map_ofNat, hg] using p.value.star
  · simpa [nA, A, theta_conj, hg, hv] using hd.star
  · simpa [nL, mlam_conj, map_ofNat, hg] using he.star
  · exact fun h => False.elim ((p.high (by simpa using h)).2.1 rfl)
  · intro _
    simpa using p.edge rfl

lemma profile (hx : ∀ᶠ i in F, Region (x i)) : ∃ a b c, Profile F x a b c := by
  rcases limit_region hx with ⟨z, hz, h⟩|h|h|h
  · exact profile_regular
      ((analytic_tau hz.im).continuousAt.tendsto.comp h)
      ((analytic_A hz.im).continuousAt.tendsto.comp h)
      ((analytic_mlam hz.im).continuousAt.tendsto.comp h)
      ((analytic_j hz.im).continuousAt.tendsto.comp h)
      (fun he => (j_ne hz.im he).elim)
      (fun _ => ⟨z, hz, rfl, rfl, h⟩)
  · have hl := tendsto_comap_iff.mpr (show Tendsto (im ∘ x) F atTop from h)
    exact profile_regular (limit_high h) (tendsto_A.comp hl) (tendsto_mlam.comp hl)
      (tendsto_j.comp hl) (fun _ => ⟨rfl, hl⟩) (fun he => (he rfl).elim)
  · obtain ⟨_, _, p⟩ := profile_one hx h
    exact ⟨_, _, _, p⟩
  · obtain ⟨_, _, p⟩ := profile_neg hx h
    exact ⟨_, _, _, p⟩

lemma compact_fiber_limit (hx : ∀ᶠ i in F, Region (x i))
    (h : Tendsto (fun i => mlam (x i)) F (𝓝 z)) :
    (∃ w, Region w ∧ Tendsto x F (𝓝 w)) ∨ Tendsto x F atI := by
  obtain ⟨a, b, c, p⟩ := profile hx
  by_cases hc : c = 0
  · exact .inr (p.high hc).2.2
  have hb : b ≠ 0 := by
    intro he
    have l := tendsto_nhds_unique p.value
      (((h.mul (h.const_sub 1)).div_const 16).mul (p.scale.ofReal.pow 8))
    exact hc (by simpa [he] using l)
  obtain ⟨w, hw, _, _, hl⟩ := p.finite hb hc
  exact .inl ⟨w, hw, hl⟩

lemma lower_uniform (s : ι → Prop) (f : ι → ℝ)
    (h : ∀ (U : Ultrafilter ℕ) (x : ℕ → ι), (∀ i, s (x i)) →
      ∃ a, 0 < a ∧ Tendsto (fun i => f (x i)) U (𝓝 a)) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, s x → 1 ≤ K * f x := by
  by_contra! he
  choose y hy hlt using fun n : ℕ => he (n+1) (by positivity)
  obtain ⟨a, ha, hlim⟩ := h (Ultrafilter.of atTop) y hy
  refine ha.not_ge (le_of_tendsto_of_tendsto' hlim
    (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le atTop)) ?_)
  exact fun n => (le_div_iff₀' (by positivity)).mpr (hlt n).le

private lemma max_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ z, Region z →
    1 + ‖nA z‖ + ‖nL z‖ + ‖nJ z‖ ≤ K := by
  obtain ⟨K, _, h⟩ := lower_uniform Region
    (fun z => (1 + ‖nA z‖ + ‖nL z‖ + ‖nJ z‖)⁻¹) (by
      intro F x hx
      obtain ⟨_, _, _, p⟩ := profile (F := F) (.of_forall hx)
      obtain ⟨_, hA⟩ := p.theta
      obtain ⟨_, hL⟩ := p.lam
      refine ⟨_, ?_, (((hA.norm.const_add 1).add hL.norm).add p.value.norm).inv₀ (by positivity)⟩
      positivity)
  refine ⟨max 1 K, le_max_left .., fun z hz => le_trans ?_ (le_max_right ..)⟩
  have := h z hz
  rwa [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at this

lemma upper_bounds : ∃ K : ℝ, 0 < K ∧ ∀ z, Region z →
    ‖jacobiTheta z‖ ≤ K * v z * g z ∧
    ‖1 - 2 * mlam z‖ * g z ^ 4 ≤ K ∧
    ‖j z‖ * g z ^ 8 ≤ K := by
  obtain ⟨K, hK, h⟩ := max_bound
  refine ⟨K, by linarith, fun z hz => ?_⟩
  specialize h z hz
  have hA := norm_nonneg (nA z)
  have hL := norm_nonneg (nL z)
  have hJ := norm_nonneg (nJ z)
  have hg := g_pos z
  have hv := v_pos z
  refine ⟨?_, ?_, ?_⟩
  · have ha : ‖nA z‖ ≤ K^4 :=
      le_trans (show ‖nA z‖ ≤ K by linarith) (le_self_pow₀ hK (by decide))
    rw [nA, A, norm_div, norm_pow, norm_pow, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hv, norm_real, Real.norm_eq_abs, abs_of_pos hg,
      div_le_iff₀ (by positivity), ← mul_pow, ← mul_assoc] at ha
    exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) ha
  · simpa [nL, norm_mul, abs_of_pos hg] using (show ‖nL z‖ ≤ K by linarith)
  · simpa [nJ, norm_mul, abs_of_pos hg] using (show ‖nJ z‖ ≤ K by linarith)

lemma lower_bound : ∃ K : ℝ, 0 < K ∧ ∀ z, Region z → tau z ∈ band →
    1 ≤ K * ‖j z‖ * g z ^ 8 := by
  obtain ⟨K, hK, h⟩ := lower_uniform (fun z => Region z ∧ tau z ∈ band)
    (fun z => ‖nJ z‖) (by
      intro F x hx
      obtain ⟨a, b, c, p⟩ := profile (F := F) (.of_forall fun i => (hx i).1)
      refine ⟨_, norm_pos_iff.mpr ?_, p.value.norm⟩
      intro he
      have : -(1/2) ≤ a := ge_of_tendsto' p.real fun i => (hx i).2.1
      linarith [(p.high he).1])
  refine ⟨K, hK, fun z hz ht => ?_⟩
  simpa [nJ, norm_mul, abs_of_pos (g_pos z), mul_assoc] using h z ⟨hz, ht⟩

end ModularBuild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
