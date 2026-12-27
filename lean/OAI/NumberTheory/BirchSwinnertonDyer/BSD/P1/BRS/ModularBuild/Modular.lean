module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.ModularBuild.MLimits

/-!
# Modular separation and estimates

For BRS interpolation. Topological argument for univalence in the
interior; uniform exponential difference-kernel bound away from alignment
of poles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

namespace ModularBuild

open Complex Set Filter Function.Periodic
open scoped Real Topology ComplexConjugate

variable {z : ℂ}

lemma q_periodic : Function.Periodic q 2 := by
  intro z
  rw [q, mul_add, exp_add, mul_comm _ (2 : ℂ), ← mul_assoc, exp_two_pi_mul_I, mul_one, q]

lemma continuous_q : Continuous q := by
  rw [← qParam_two]
  exact continuous_qParam

lemma q_mod {z w : ℂ} (h : q z = q w) : ∃ n : ℤ, z = w + n * 2 := by
  rw [← qParam_two] at h
  obtain ⟨i, hi⟩ := qParam_left_inv_mod_period two_ne_zero z
  obtain ⟨j, hj⟩ := qParam_left_inv_mod_period two_ne_zero w
  rw [h, hj, ofReal_ofNat] at hi
  refine ⟨j - i, ?_⟩
  push_cast
  linear_combination -hi

/-- Image points in the nome disk (excluding the origin). -/
private def fiber (a : ℂ) := {r | ∃ z : ℂ, Region z ∧ mlam z = a ∧ q z = r}

variable {a : ℂ}

private lemma upper_fiber {s : Set ℂ} (h : ∀ r ∈ fiber a, s ∈ 𝓝 r)
    (h0 : a = 0 → s ∈ 𝓝 (0 : ℂ)) : ∀ᶠ b in 𝓝 a, fiber b ⊆ s := by
  by_contra he
  obtain ⟨u, hu, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp he)
  have H (n : ℕ) : ∃ z, Region z ∧ mlam z = u n ∧ q z ∉ s := by
    obtain ⟨_, ⟨z, hz, hz', rfl⟩, hq⟩ := not_subset.mp (hbad n)
    exact ⟨z, hz, hz', hq⟩
  choose x hx hx' hm using H
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : Tendsto (fun n => mlam (x n)) F (𝓝 a) :=
    (hu.mono_left (Ultrafilter.of_le atTop)).congr (fun n => (hx' n).symm)
  suffices he : ∀ᶠ n in F, q (x n) ∈ s by
    obtain ⟨n, hn⟩ := he.exists
    exact hm n hn
  rcases compact_fiber_limit (.of_forall hx) hl with ⟨z, hz, hlim⟩|hinf
  · have e := tendsto_nhds_unique ((analytic_mlam hz.im).continuousAt.tendsto.comp hlim) hl
    exact (continuous_q.continuousAt.tendsto.comp hlim) (h _ ⟨_, hz, e, rfl⟩)
  · exact (tendsto_q.comp hinf) (h0 (tendsto_nhds_unique hl (tendsto_mlam.comp hinf)))

private lemma lower_fiber (hz : Region z) (he : 1 < ‖z‖)
    {s : Set ℂ} (h : s ∈ 𝓝 (q z)) : ∀ᶠ b in 𝓝 (mlam z), (fiber b ∩ s).Nonempty := by
  rw [← (analytic_mlam hz.im).hasStrictDerivAt.map_nhds_eq (deriv_mlam_ne hz.im), eventually_map]
  have hf : ∀ᶠ x in 𝓝 z, 1 < ‖fold x‖ :=
    continuous_norm_fold.continuousAt.tendsto.eventually
      (lt_mem_nhds (by rwa [norm_fold hz.re]))
  filter_upwards [hf, eventually_upper hz.im, continuous_q.continuousAt h] with x he' hx hq
  exact ⟨q x, ⟨fold x, ⟨hx, abs_re_fold x, he'.le⟩, apply_fold mlam_periodic x,
    apply_fold q_periodic x⟩, hq⟩

private lemma lower (ha : a.re ≠ 1/2) {r : ℂ} (hr : r ∈ fiber a)
    {s : Set ℂ} (h : s ∈ 𝓝 r) : ∀ᶠ b in 𝓝 a, (fiber b ∩ s).Nonempty := by
  obtain ⟨z, hz, rfl, rfl⟩ := hr
  exact lower_fiber hz
    (hz.one.lt_of_ne' fun e => ha (re_mlam_arc hz.im e)) h

private lemma propagate (P : ℂ → Prop) {s : Set ℂ} (ho : IsOpen s) (hs : IsPreconnected s)
    (hyes : ∀ x ∈ s, P x → ∀ᶠ y in 𝓝 x, P y)
    (hno : ∀ x ∈ s, ¬P x → ∀ᶠ y in 𝓝 x, ¬P y)
    {b : ℂ} (hb : b ∈ s) (h : P b) (ha : a ∈ s) : P a := by
  have h1 : IsOpen (s ∩ {x | P x}) :=
    isOpen_iff_mem_nhds.mpr fun _ hx => inter_mem (ho.mem_nhds hx.1) (hyes _ hx.1 hx.2)
  have h2 : IsOpen (s ∩ {x | ¬P x}) :=
    isOpen_iff_mem_nhds.mpr fun _ hx => inter_mem (ho.mem_nhds hx.1) (hno _ hx.1 hx.2)
  by_contra h'
  obtain ⟨_, _, ⟨_, hy⟩, _, hn⟩ := hs _ _ h1 h2 (by grind) ⟨b, hb, hb, h⟩ ⟨a, ha, ha, h'⟩
  exact hn hy

private lemma no_right (ha : 1/2 < a.re) : fiber a = ∅ := by
  refine propagate (fun w => fiber w = ∅)
    (isOpen_lt continuous_const continuous_re)
    (convex_halfSpace_re_gt (1/2)).isPreconnected ?_ ?_ (b := 1) (by norm_num) ?_ ha
  · intro x (hx : 1/2 < x.re) h
    have ne : x ≠ 0 := by rintro rfl; norm_num at hx
    simpa using (upper_fiber (a := x) (s := ∅) (by simp [h]) (by simp [ne]))
  · intro x (hx : 1/2 < x.re) h
    obtain ⟨r, hr⟩ := Set.nonempty_iff_ne_empty.mpr h
    simpa [Set.nonempty_iff_ne_empty] using lower hx.ne' hr univ_mem
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨z, hz, h, _⟩
    exact one_sub_ne hz.im (sub_eq_zero.mpr h.symm)

lemma exterior_left (hz : Region z) (he : 1 < ‖z‖) : (mlam z).re < 1/2 := by
  by_contra! h
  have lim : Tendsto (fun t : ℝ => mlam z + t) (𝓝[>] 0) (𝓝 (mlam z)) := by
    have : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using this.ofReal.const_add (mlam z)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hne⟩ := (hp.and
    (lim.eventually (lower_fiber hz he univ_mem))).exists
  have := no_right (a := mlam z + t) (by simp; linarith)
  simp [this] at hne

private lemma fiber_zero : fiber 0 = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨z, hz, h, _⟩
  exact mlam_ne hz.im h

private lemma fiber_disk {r : ℂ} (hr : r ∈ fiber a) : disk r = a ∧ ‖r‖ < 1 := by
  obtain ⟨z, hz, rfl, rfl⟩ := hr
  exact ⟨disk_q z, q_lt hz.im⟩

private lemma unique_left (ha : a.re < 1/2) : (fiber a).Subsingleton := by
  refine propagate (fun w => (fiber w).Subsingleton)
    (isOpen_lt continuous_re continuous_const)
    (convex_halfSpace_re_lt (1/2)).isPreconnected ?_ ?_ (b := 0) (by norm_num)
    (by simp [fiber_zero]) ha
  · intro x _ h
    obtain ⟨r, hr, he, h0⟩ :
        ∃ r, ‖r‖ < 1 ∧ (∀ t ∈ fiber x, t = r) ∧ (x = 0 → r = 0) := by
      rcases (fiber x).eq_empty_or_nonempty with hempty|⟨r, hr⟩
      · exact ⟨0, by simp, by simp [hempty], fun _ => rfl⟩
      · refine ⟨r, (fiber_disk hr).2, fun t ht => h ht hr, ?_⟩
        rintro rfl; simp [fiber_zero] at hr
    obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, ∀ᶠ t in 𝓝 r, f (disk t) = t :=
      ⟨_, ((analytic_disk hr).hasStrictDerivAt.hasStrictFDerivAt_equiv
        (deriv_disk_ne hr)).eventually_left_inverse⟩
    filter_upwards [upper_fiber (s := {t | f (disk t) = t})
      (fun t ht => (he t ht).symm ▸ hf) (fun h => h0 h ▸ hf)] with y hy
    intro t ht u hu
    rw [← (hy ht : f (disk t) = t), ← (hy hu : f (disk u) = u), (fiber_disk ht).1,
        (fiber_disk hu).1]
  · intro x (hx : x.re < 1/2) h
    obtain ⟨r, hr, t, ht, hne⟩ := not_subsingleton_iff.mp h
    obtain ⟨u, v, hu, hv, hru, htv, hd⟩ := t2_separation hne
    filter_upwards [lower hx.ne hr (hu.mem_nhds hru), lower hx.ne ht (hv.mem_nhds htv)]
    rintro _ ⟨r', hr', hru'⟩ ⟨t', ht', htv'⟩ hsub
    exact disjoint_left.mp hd hru' ((hsub ht' hr') ▸ htv')

lemma region_left (hz : Region z) : (mlam z).re ≤ 1/2 := by
  rcases hz.one.eq_or_lt with e|h
  · exact (re_mlam_arc hz.im e.symm).le
  · exact (exterior_left hz h).le

lemma j_exterior {w : ℂ} (hz : Region z) (he : 1 < ‖z‖) (hw : Region w)
    (h : j z = j w) : q z = q w := by
  have hlt := exterior_left hz he
  have prod : (mlam z - mlam w) * (1 - mlam z - mlam w) = 0 := by
    unfold j at h
    linear_combination 16*h
  have e : mlam z = mlam w := by
    rcases mul_eq_zero.mp prod with h|h
    · exact sub_eq_zero.mp h
    · have := congrArg re h
      simp at this
      linarith [region_left hw]
  exact unique_left hlt ⟨z, hz, rfl, rfl⟩ ⟨w, hw, e.symm, rfl⟩

lemma eq_of_q {w : ℂ} (hz : |z.re| ≤ 1) (hw : |w.re| < 1)
    (h : q z = q w) : z = w := by
  obtain ⟨n, e⟩ := q_mod h
  rw [abs_le] at hz
  rw [abs_lt] at hw
  have hr : z.re = w.re + n * 2 := by rw [e]; simp
  have hn : -1 < n ∧ n < 1 := by
    exact_mod_cast (show -1 < (n:ℝ) ∧ (n:ℝ) < 1 by constructor <;> linarith)
  simpa [show n = 0 by omega] using e

lemma X_eq {w : ℂ} (hz : Region z) (hw : Region w) (ht : tau w ∈ band)
    (h : j z = j w) : X z = X w := by
  have hr := (interior hw.im ht).2
  rcases hz.one.lt_or_eq with he|he
  · rw [eq_of_q hz.re hr (j_exterior hz he hw h)]
  rcases hw.one.lt_or_eq with he'|he'
  · rw [eq_of_q hz.re hr (j_exterior hw he' hz h.symm).symm]
  rw [X, X, (tau_zero hz.im).mpr he.symm, (tau_zero hw.im).mpr he'.symm]

lemma den_zero {t : ℂ} (hz : Region z) (he : 1 < ‖z‖) (ht : t ∈ band) :
    den z t = 0 ↔ t = tau z := by
  rw [den, sub_eq_zero, eq_comm (a := (1:ℂ)), ← div_eq_mul_inv,
    div_eq_one_iff_eq (j_ne (u_im ht))]
  constructor
  · intro h
    have hr := (interior (u_im ht) (by rwa [tau_u ht])).2
    rw [eq_of_q hz.re hr (j_exterior hz he (u_region ht) h), tau_u ht]
  · rintro rfl
    rw [u_tau hz.im ht]

lemma base_ne (hz : Region z) (he : 1 < ‖z‖) : base z ≠ 0 := by
  refine mul_ne_zero (theta_ne hz.im) (fun h => ?_)
  have := congrArg re h
  simp at this
  linarith [exterior_left hz he]

lemma analytic_density {t : ℂ} (ht : t ∈ band) : AnalyticAt ℂ density t :=
  (((analytic_theta (u_im ht)).comp (u_analytic ht)).pow _).mul (u_analytic ht).deriv

lemma den_deriv (hz : Region z) (he : 1 < ‖z‖) (ht : tau z ∈ band) :
    u (tau z) = z ∧
    HasDerivAt (den z) (π * I * base z * density (tau z)) (tau z) ∧
    base z * density (tau z) ≠ 0 := by
  have hu := u_im ht
  have e := u_tau hz.im ht
  refine ⟨e, ?_, mul_ne_zero (base_ne hz he)
    (mul_ne_zero (pow_ne_zero _ (theta_ne hu)) (deriv_u_ne ht))⟩
  have h := (hasDerivAt_j hu).comp (tau z) (u_analytic ht).differentiableAt.hasDerivAt
  convert! ((h.inv (j_ne hu)).const_mul (j z)).const_sub 1 using 1
  rw [Function.comp_apply, density, e, base, A]
  have := j_ne hz.im
  field_simp

/-! Uniform separation for j. -/

variable {ι : Type} {F : Ultrafilter ι} {x y : ι → ℂ} {a₁ a₂ b₁ b₂ r : ℝ} {c₁ c₂ : ℂ}

private lemma profile_eq
    (p₁ : Profile F x a₁ b₁ c₁) (p₂ : Profile F y a₂ b₂ c₂)
    (ha : a₂ ∈ Icc (-(1/2)) 0) (hr : r ∈ Icc 0 1)
    (hw : r * (b₁^8 + b₂^8) = b₁^8)
    (h : c₁ * (1 - r) = c₂ * r) : a₁ = a₂ := by
  have e : c₁ * (b₂ : ℂ)^8 = c₂ * (b₁ : ℂ)^8 := by
    have hh := congrArg ofReal hw
    push_cast at hh
    linear_combination ((b₁:ℂ)^8 + (b₂:ℂ)^8)*h + (c₁ + c₂)*hh
  have hc₂ : c₂ ≠ 0 := by intro he; linarith [ha.1, (p₂.high he).1]
  by_cases hb₁ : b₁ = 0
  · have hc₁ : c₁ ≠ 0 := by intro he; exact (p₁.high he).2.1 hb₁
    have hb₂ : b₂ = 0 := by simpa [hc₁, hb₁] using e
    obtain ⟨h₁, n₁, d₁⟩ := p₁.edge hb₁
    obtain ⟨h₂, n₂, d₂⟩ := p₂.edge hb₂
    have hh := congrArg norm h
    rw [norm_mul, norm_mul, n₁, n₂, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      norm_real, Real.norm_eq_abs] at hh
    rw [abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.mpr hr.2)] at hh
    rw [show r = 1/2 by linarith only [hh]] at h
    push_cast at h
    rw [show c₁ = c₂ by linear_combination 2*h] at d₁
    have hi {a : ℝ} (ha : a ∈ Icc (-1) 0) : -(π*a) ∈ Icc 0 π :=
      ⟨by nlinarith only [ha.2, Real.pi_pos], by nlinarith only [ha.1, Real.pi_pos]⟩
    apply mul_left_cancel₀ Real.pi_ne_zero
    apply neg_injective
    apply Real.injOn_cos (hi h₁) (hi h₂)
    rw [Real.cos_neg, Real.cos_neg]; linarith only [d₁, d₂]
  · have hne₁ : (b₁ : ℂ)^8 ≠ 0 := by simpa using hb₁
    have hne : c₁ * (b₂ : ℂ)^8 ≠ 0 := e ▸ mul_ne_zero hc₂ hne₁
    have hne₂ := right_ne_zero_of_mul hne
    have hb₂ : b₂ ≠ 0 := by simpa using hne₂
    obtain ⟨z, hz, rfl, rfl, _⟩ := p₁.finite hb₁ (left_ne_zero_of_mul hne)
    obtain ⟨w, hw', rfl, rfl, _⟩ := p₂.finite hb₂ hc₂
    apply X_eq hz hw' ha
    apply mul_right_cancel₀ hne₁
    apply mul_right_cancel₀ hne₂
    rw [e]; ring

private def ratio (z w : ℂ) := g z ^ 8 / (g z ^ 8 + g w ^ 8)
private def gap (z w : ℂ) := ‖nJ z * (1 - ratio z w) - nJ w * ratio z w‖

private lemma gap_eq (z w : ℂ) :
    gap z w = ‖j z - j w‖ * g z ^ 8 * g w ^ 8 / (g z ^ 8 + g w ^ 8) := by
  have hz := g_pos z
  have hw := g_pos w
  let c := g z ^ 8 * g w ^ 8 / (g z ^ 8 + g w ^ 8)
  have e : nJ z * (1 - ratio z w) - nJ w * ratio z w = (j z - j w) * (c : ℂ) := by
    have hn : (g z : ℂ)^8 + (g w : ℂ)^8 ≠ 0 := by
      exact_mod_cast (show g z ^ 8 + g w ^ 8 ≠ 0 by positivity)
    unfold nJ ratio c
    push_cast
    field_simp; ring
  rw [gap, e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < c by unfold c; positivity)]
  unfold c; ring

private lemma gap_limit {ε : ℝ} (hε : 0 < ε)
    (hx : ∀ i, Region (x i)) (hy : ∀ i, Region (y i)) (ht : ∀ i, tau (y i) ∈ band)
    (hd : ∀ i, ε ≤ |X (y i) - X (x i)|) :
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun i => gap (x i) (y i)) F (𝓝 d) := by
  obtain ⟨a₁, b₁, c₁, p₁⟩ := profile (F := F) (.of_forall hx)
  obtain ⟨a₂, b₂, c₂, p₂⟩ := profile (F := F) (.of_forall hy)
  have hr : ∀ᶠ i in F, ratio (x i) (y i) ∈ Icc 0 1 := by
    refine .of_forall fun i => ?_
    have := g_pos (x i)
    have := g_pos (y i)
    unfold ratio
    exact ⟨by positivity, (div_le_one (by positivity)).mpr
      (le_add_of_nonneg_right (by positivity))⟩
  obtain ⟨r, hr, h⟩ := ultralimit isCompact_Icc hr
  have e : r * (b₁^8 + b₂^8) = b₁^8 := by
    apply tendsto_nhds_unique
      (h.mul ((p₁.scale.pow 8).add (p₂.scale.pow 8)))
    refine (p₁.scale.pow 8).congr fun i => ?_
    have := g_pos (x i)
    have := g_pos (y i)
    rw [ratio, div_mul_cancel₀ _ (by positivity)]
  refine ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr ?_),
    ((p₁.value.mul (h.ofReal.const_sub 1)).sub (p₂.value.mul h.ofReal)).norm⟩
  intro he
  have heq := profile_eq p₁ p₂
    (isClosed_Icc.mem_of_tendsto p₂.real (.of_forall ht)) hr e he
  have := ge_of_tendsto' (p₂.real.sub p₁.real).abs hd
  exact hε.not_ge (by simpa [heq] using this)

lemma uniform_gap {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ z w, Region z → Region w → tau w ∈ band → ε ≤ |X w - X z| →
      g z ^ 8 + g w ^ 8 ≤ K * ‖j z - j w‖ * g z ^ 8 * g w ^ 8 := by
  obtain ⟨K, hK, h⟩ := lower_uniform
    (fun p : ℂ × ℂ => Region p.1 ∧ Region p.2 ∧ tau p.2 ∈ band ∧ ε ≤ |X p.2 - X p.1|)
    (fun p => gap p.1 p.2)
    fun _ _ hp => gap_limit hε (fun i => (hp i).1) (fun i => (hp i).2.1)
      (fun i => (hp i).2.2.1) (fun i => (hp i).2.2.2)
  refine ⟨K, hK, fun z w hz hw ht hd => ?_⟩
  have := g_pos z
  have := g_pos w
  have h' : 1 ≤ K * gap z w := h (z, w) ⟨hz, hw, ht, hd⟩
  rw [gap_eq, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul] at h'
  simpa only [mul_assoc] using h'

/-! Analytic estimates in straightening coordinates. -/

private lemma base_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ z, Region z → ‖base z‖ ≤ K * v z / g z ^ 3 := by
  obtain ⟨K, hK, h⟩ := upper_bounds
  refine ⟨K^2, by positivity, fun z hz => ?_⟩
  have := g_pos z
  have := v_pos z
  obtain ⟨ha, hb, _⟩ := h z hz
  rw [← le_div_iff₀ (by positivity)] at hb
  rw [base, norm_mul]
  calc
    _ ≤ (K * v z * g z) * (K / g z ^ 4) := by gcongr
    _ = _ := by field_simp

private lemma density_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ band, ‖density t‖ ≤ K * g (u t)^3 / v (u t) := by
  obtain ⟨K, hK, h⟩ := upper_bounds
  refine ⟨K^3 * 8, by positivity, fun t ht => ?_⟩
  have := g_pos (u t)
  have := v_pos (u t)
  have ha := (h _ (u_region ht)).1
  have hd : ‖deriv u t‖ ≤ 8 / v (u t)^4 := by
    rw [le_div_iff₀' (by positivity), show 4 = 2 * 2 from rfl, pow_mul, v_sq, Y, tau_u ht]
    exact deriv_u_bound ht
  rw [density, norm_mul, norm_pow]
  calc
    _ ≤ (K * v (u t) * g (u t)) ^ 3 * (8 / v (u t)^4) := by gcongr
    _ = _ := by field_simp

lemma taper : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ band,
    ‖density t‖ ≤ C * rexp (-|t.im|) ∧
    ‖(j (u t))⁻¹‖ ≤ C * rexp (-|t.im|) := by
  obtain ⟨K, hK, h⟩ := density_bound
  obtain ⟨L, hL, l⟩ := lower_bound
  refine ⟨max K L, by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · have := g_pos (u t)
    calc
      _ ≤ K * g (u t)^3 / v (u t) := h t ht
      _ ≤ K * g (u t)^3 := div_le_self (by positivity) (v_ge _)
      _ ≤ _ := by
        refine mul_le_mul (le_max_left ..) ?_ (by positivity) (by positivity)
        rw [g, Y, tau_u ht, ← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        nlinarith [Real.pi_gt_three, abs_nonneg t.im]
  · rw [norm_inv]
    have := g_pos (u t)
    calc
      _ ≤ L * g (u t)^8 := by
        rw [← one_div, div_le_iff₀ (norm_pos_iff.mpr (j_ne (u_im ht))), mul_right_comm]
        exact l _ (u_region ht) (by rwa [tau_u ht])
      _ ≤ _ := by
        refine mul_le_mul (le_max_right ..) ?_ (by positivity) (by positivity)
        rw [g, Y, tau_u ht, ← Real.exp_nat_mul, Real.exp_le_exp]
        push_cast
        nlinarith [Real.pi_gt_three, abs_nonneg t.im]

private lemma den_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ z, Region z → ∀ t ∈ band, ε ≤ |t.re - X z| →
    g z ^ 8 + g (u t) ^ 8 ≤ K * ‖den z t‖ * g z ^ 8 := by
  obtain ⟨K, hK, h⟩ := upper_bounds
  obtain ⟨L, hL, l⟩ := uniform_gap hε
  refine ⟨L*K, by positivity, fun z hz t ht he => ?_⟩
  have e : j z - j (u t) = -(den z t * j (u t)) := by
    have := j_ne (u_im ht)
    rw [den]
    field_simp; ring
  calc
    _ ≤ L * ‖j z - j (u t)‖ * g z ^ 8 * g (u t) ^ 8 :=
      l _ _ hz (u_region ht) (by rwa [tau_u ht]) (by simpa [X, tau_u ht])
    _ = L * (‖j (u t)‖ * g (u t) ^ 8) * ‖den z t‖ * g z ^ 8 := by
      rw [e, norm_neg, norm_mul]
      ring
    _ ≤ _ := by gcongr; exact (h _ (u_region ht)).2.2

private lemma weight (z w : ℂ) :
    v z * g z ^ 5 * g w ^ 3 ≤
      rexp (-|Y w - Y z|) * v w * (g z ^ 8 + g w ^ 8) := by
  have := g_pos z
  have := g_pos w
  have := v_pos z
  have := v_pos w
  rcases le_total (Y z) (Y w) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hv : v z ≤ v w := by unfold v; gcongr
    have hg : g w ^ 3 ≤ rexp (-(Y w - Y z)) * g z ^ 3 := by
      simp only [g, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith only [Real.pi_gt_three, h]
    calc
      _ ≤ v w * g z ^ 5 * (rexp (-(Y w - Y z)) * g z ^ 3) := by gcongr
      _ = rexp (-(Y w - Y z)) * v w * g z ^ 8 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · let d := Y z - Y w
    have hd : 0 ≤ d := sub_nonneg.mpr h
    have hv : v z ≤ v w * rexp (d/2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, v_sq, v_sq, ← Real.exp_nat_mul, show (↑(2:ℕ) : ℝ) * (d/2) = d by
        push_cast; ring]
      have hw := Y_nonneg w
      calc
        _ = 1 + Y w + d := by unfold d; ring
        _ ≤ (1 + Y w) * (d + 1) := by nlinarith only [hw, hd]
        _ ≤ _ := by gcongr; exact Real.add_one_le_exp _
    have hg : rexp (d/2) * g z ^ 5 ≤ rexp (-d) * g w ^ 5 := by
      simp only [g, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, d]
      push_cast
      nlinarith only [Real.pi_gt_three, h]
    rw [show |Y w - Y z| = d by rw [abs_sub_comm, abs_of_nonneg hd]]
    calc
      _ ≤ v w * rexp (d/2) * g z ^ 5 * g w ^ 3 := by gcongr
      _ ≤ v w * (rexp (-d) * g w ^ 5) * g w ^ 3 := by rw [mul_assoc (v w)]; gcongr
      _ = rexp (-d) * v w * g w ^ 8 := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

lemma separated {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, Region z → ∀ t ∈ band, ε ≤ |t.re - X z| →
      1 ≤ C * ‖den z t‖ ∧ ‖form z t‖ ≤ C * rexp (-abs (|t.im| - Y z)) := by
  obtain ⟨D, hD, d⟩ := den_bound hε
  obtain ⟨K, hK, k⟩ := base_bound
  obtain ⟨L, hL, l⟩ := density_bound
  refine ⟨max D (K*L*D), by positivity, fun z hz t ht he => ?_⟩
  have gz := g_pos z
  have gt := g_pos (u t)
  have vz := v_pos z
  have vt := v_pos (u t)
  specialize d z hz t ht he
  have hd : 1 ≤ D * ‖den z t‖ := by
    apply le_of_mul_le_mul_right _ (pow_pos gz 8)
    rw [one_mul]
    exact (le_add_of_nonneg_right (by positivity)).trans d
  have dp : 0 < ‖den z t‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hd) hD.le
  constructor
  · exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left ..) dp.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
  rw [show |t.im| = Y (u t) by rw [Y, tau_u ht], form, norm_div, norm_mul, div_le_iff₀ dp]
  refine le_trans (mul_le_mul (k z hz) (l t ht) (norm_nonneg _) (by positivity)) ?_
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos gz 5)
  linear_combination K * L * weight z (u t) +
    (K * L * rexp (-|Y (u t) - Y z|) * v (u t)) * d

theorem modular : Modular where
  j_periodic := j_periodic
  base_periodic := base_periodic
  j_analytic := analytic_j
  base_analytic := analytic_base
  j_ne := j_ne
  j_S := j_S
  base_S := base_S
  tau_analytic := analytic_tau
  tau_S := tau_S
  tau_zero := tau_zero
  tau_neg := tau_neg
  u_analytic := u_analytic
  u_region := u_region
  density_analytic := analytic_density
  den_zero := den_zero
  den_deriv := den_deriv
  taper := taper
  separated := separated

end ModularBuild
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
