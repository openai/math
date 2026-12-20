module
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

set_option autoImplicit false

noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.BSD.C09.Derivative

@[expose] public section

/-- Upper bound in the limit. Avoids finiteness or boundedness preconditions. -/
def Up (f : ℕ → ℝ) (c : ℝ) := ∀ d : ℝ, c < d → ∀ᶠ n in atTop, f n < d

namespace Up

variable {f g : ℕ → ℝ} {c b : ℝ}

lemma tendsto (h : Tendsto f atTop (𝓝 c)) : Up f c := fun _ hd =>
  h.eventually (gt_mem_nhds hd)

lemma mono (h : Up f c) (hg : ∀ᶠ n in atTop, g n ≤ f n) : Up g c := by
  intro d hd
  filter_upwards [hg, h d hd] with n h₁ h₂
  exact lt_of_le_of_lt h₁ h₂

lemma weaken (h : Up f c) (hb : c ≤ b) : Up f b := fun _ hd => h _ (hb.trans_lt hd)

lemma le_of_ge (h : Up f c) (hb : ∀ᶠ n in atTop, b ≤ f n) : b ≤ c := by
  by_contra! hlt
  obtain ⟨_, hb', hc'⟩ := (hb.and (h b hlt)).exists
  exact hc'.not_ge hb'

lemma add (hf : Up f c) (hg : Up g b) : Up (fun n => f n + g n) (c+b) := by
  intro d hd
  obtain ⟨d', hlo, hhi⟩ := exists_between (show c < d-b by linarith)
  filter_upwards [hf d' hlo, hg (d-d') (by linarith)] with n h₁ h₂
  linarith

lemma of_limit {ι : Type*} {l : Filter ι} [l.NeBot] {g : ι → ℝ}
    (hc : Tendsto g l (𝓝 c)) (h : ∀ᶠ i in l, Up f (g i)) : Up f c := by
  intro d hd
  obtain ⟨i, hgd, hf⟩ := ((hc.eventually (gt_mem_nhds hd)).and h).exists
  exact hf _ hgd

end Up

section

variable {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Limiting upper barrier. Compare states whose keys move linearly on scale `ep`,
allowing also an increase in error at a fixed rate. -/
structure Contact (key : S → E) (err val : S → ℝ) where
  point : E × ℝ
  x : ℕ → S
  tends : Tendsto (fun n => (key (x n), err (x n))) atTop (𝓝 point)
  ep : ℕ → ℝ
  ep_pos : ∀ n, 0 < ep n
  ep_lim : Tendsto ep atTop (𝓝 0)
  grad : E →L[ℝ] ℝ
  fee : ℝ
  fee_nonneg : 0 ≤ fee
  test : ∀ (y : ℕ → S) (d : E) (s : ℝ),
    (∀ᶠ n in atTop, key (y n) = key (x n) + ep n • d) →
    (∀ᶠ n in atTop, err (y n) ≤ err (x n) + ep n * s) →
    Up (fun n => (val (y n) - val (x n)) / ep n) (grad d + fee * s)

structure Centering (key : S → E) (err val : S → ℝ) (v : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ err x
  dense : ∀ d, ∃ x : ℕ → S, Tendsto (key ∘ x) atTop (𝓝 d) ∧ Tendsto (err ∘ x) atTop (𝓝 0)
  center : ∀ d, Tendsto val (comap (fun x => (key x, err x)) (𝓝 (d, 0))) (𝓝 (v d))

end

end -- public

private lemma penalize {X : Type*} [TopologicalSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    {f q : X → ℝ} (hf : Continuous f) (hq : Continuous q) (hq0 : ∀ x ∈ K, 0 ≤ q x)
    {x₀ : X} (hx : x₀ ∈ K) (hx0 : q x₀ = 0)
    (h : ∀ y ∈ K, q y = 0 → f x₀ ≤ f y → y ∈ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ y ∈ K, y ∈ U ∧
      IsMaxOn (fun z => f z - M * q z) K y := by
  let F := {y : X | f x₀ ≤ f y}
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ (K ∩ F) \ U, δ ≤ q y := by
    have hF : IsCompact ((K ∩ F) \ U) :=
      (hK.inter_right (isClosed_le continuous_const hf)).diff hU
    rcases ((K ∩ F) \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨1, by norm_num, by simp [he]⟩
    obtain ⟨y, ⟨⟨hy, hfy⟩, hUy⟩, hmin⟩ := hF.exists_isMinOn hne hq.continuousOn
    exact ⟨q y, (hq0 _ hy).lt_of_ne (fun he => hUy (h y hy he.symm hfy)), fun _ hy => hmin hy⟩

  obtain ⟨z, _, hz⟩ := hK.exists_isMaxOn ⟨_, hx⟩ hf.continuousOn
  let M := (f z - f x₀ + 1) / δ
  have hM : 0 ≤ M := div_nonneg (add_nonneg (sub_nonneg.mpr (hz hx)) zero_le_one) hδ.le
  obtain ⟨y, hy, hymax⟩ := hK.exists_isMaxOn ⟨_, hx⟩
    (hf.sub (continuous_const (y := M) |>.mul hq)).continuousOn
  refine ⟨M, hM, y, hy, ?_, hymax⟩
  have hfy : f x₀ ≤ f y - M * q y := by
    calc f x₀ = f x₀ - M * q x₀ := by rw [hx0, mul_zero, sub_zero]
         _ ≤ _ := hymax hx
  by_contra hUy
  have hF : f x₀ ≤ f y := by linarith [mul_nonneg hM (hq0 _ hy)]
  have : M * δ ≤ M * q y :=
    mul_le_mul_of_nonneg_left (hδ' y ⟨⟨hy, hF⟩, hUy⟩) hM
  rw [show M * δ = _ from div_mul_cancel₀ _ hδ.ne'] at this
  linarith only [this, hfy, show f y ≤ f z from hz hy]

section Quad
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open scoped RealInnerProductSpace

private def quad (d : E) : ℝ := ‖toEuclidean d‖ ^ 2

private def slope (d : E) : E →L[ℝ] ℝ :=
  (2:ℝ) • ((innerSL ℝ (toEuclidean d)).comp toEuclidean.toContinuousLinearMap)

private lemma slope_eq (d h : E) : slope d h = 2 * ⟪toEuclidean d, toEuclidean h⟫ := rfl

private lemma slope_continuous (h : E) : Continuous (fun d => slope d h) := by
  simp only [slope_eq]
  exact continuous_const.mul (toEuclidean.continuous.inner continuous_const)

private lemma quad_continuous : Continuous (quad (E := E)) :=
  toEuclidean.continuous.norm.pow 2

private lemma quad_nonneg (d : E) : 0 ≤ quad d := sq_nonneg _

private lemma quad_eq_zero {d : E} : quad d = 0 ↔ d = 0 := by simp [quad]

private lemma quad_shift (d h : E) (r : ℝ) :
    quad (d + r • h) = quad d + r * slope d h + r ^ 2 * quad h := by
  rw [slope_eq]
  unfold quad
  rw [map_add, map_smul, norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring
end Quad

variable {S E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {key : S → E} {err val : S → ℝ} {v : E → ℝ}

private def triple (key : S → E) (err val : S → ℝ) (s : S) : (E × ℝ) × ℝ :=
  ((key s, err s), val s)

private def zone (key : S → E) (err : S → ℝ) (d₀ : E) (r : ℝ) : Set S :=
  {s | key s ∈ Metric.closedBall d₀ r ∧ err s ≤ r}

private def graph (key : S → E) (err val : S → ℝ) (d₀ : E) (r : ℝ) :=
  closure (triple key err val '' zone key err d₀ r)

private lemma graph_compact (cv : Centering key err val v) (d₀ : E) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Ioo 0 R, IsCompact (graph key err val d₀ r) := by
  have hc := cv.center d₀
  obtain ⟨U, hU, hU'⟩ := hc (Metric.closedBall_mem_nhds (v d₀) one_pos)
  obtain ⟨r', hr', hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨r, hr, hrr⟩ := exists_between (lt_min hR hr')
  refine ⟨r, ⟨hr, (lt_min_iff.mp hrr).1⟩, ?_⟩
  apply ((isCompact_closedBall (d₀, 0) r').prod (isCompact_closedBall (v d₀) 1)).closure_of_subset
  rintro _ ⟨s, hs, rfl⟩
  have hs' : (key s, err s) ∈ Metric.closedBall (d₀, 0) r' := by
    apply Metric.closedBall_subset_closedBall (lt_min_iff.mp hrr).2.le
    rw [Metric.mem_closedBall, Prod.dist_eq]
    refine max_le hs.1 ?_
    simpa [Real.dist_eq, abs_of_nonneg (cv.nonneg s)] using hs.2
  exact ⟨hs', @hU' s (hrU hs')⟩

variable {d₀ : E} {r : ℝ}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private lemma graph_val (cv : Centering key err val v) {d : E} {b : ℝ}
    (h : ((d, 0), b) ∈ graph key err val d₀ r) : b = v d := by
  obtain ⟨seq, hmem, hseq⟩ := mem_closure_iff_seq_limit.mp h
  choose x hx hxeq using hmem
  have ht : Tendsto (triple key err val ∘ x) atTop (𝓝 ((d, 0), b)) := by
    simpa only [Function.comp_def, hxeq] using hseq
  have ht' : Tendsto (val ∘ x) atTop (𝓝 b) := ht.snd_nhds
  exact tendsto_nhds_unique ht' ((cv.center d).comp (tendsto_comap_iff.mpr ht.fst_nhds))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private lemma graph_center (cv : Centering key err val v) (hr : 0 < r)
    {d : E} (hd : d ∈ Metric.ball d₀ r) : ((d, 0), v d) ∈ graph key err val d₀ r := by
  obtain ⟨x, hx, hx'⟩ := cv.dense d
  have hp := hx.prodMk_nhds hx'
  have hv := (cv.center d).comp (tendsto_comap_iff.mpr hp)
  apply mem_closure_of_tendsto (hp.prodMk_nhds hv)
  filter_upwards [hx.eventually (Metric.isOpen_ball.mem_nhds hd), hx'.eventually (gt_mem_nhds hr)]
    with n hn hn'
  exact ⟨x n, ⟨Metric.ball_subset_closedBall hn, le_of_lt hn'⟩, rfl⟩

private def barrier (a h : E) (b M t : ℝ) (z : (E × ℝ) × ℝ) : ℝ :=
  z.2 - b * t - M * (quad (z.1.1 - (a + t • h)) + z.1.2)

private lemma interior_max (cv : Centering key err val v) (hr : 0 < r)
    (K : IsCompact (graph key err val d₀ r))
    {a h : E} {b c : ℝ} (hc : 0 ≤ c)
    (hseg : ∀ t ∈ Icc (0:ℝ) c, a + t • h ∈ Metric.ball d₀ r)
    (hviol : v (a + c • h) < v a + b * c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ t ∈ Ico (0:ℝ) c, ∃ z ∈ graph key err val d₀ r,
      z.1.1 ∈ Metric.ball d₀ r ∧ z.1.2 < r ∧
      ∀ u ∈ Icc (0:ℝ) c, ∀ s ∈ zone key err d₀ r,
        barrier a h b M u (triple key err val s) ≤ barrier a h b M t z := by
  let U := Iio c ×ˢ ((Metric.ball d₀ r ×ˢ Iio r) ×ˢ (Set.univ : Set ℝ))
  let f (p : ℝ × (E × ℝ) × ℝ) := p.2.2 - b * p.1

  let q (p : ℝ × (E × ℝ) × ℝ) := quad (p.2.1.1 - (a + p.1 • h)) + p.2.1.2
  have herr : graph key err val d₀ r ⊆ {z | 0 ≤ z.1.2} := by
    apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
    rintro _ ⟨s, _, rfl⟩; exact cv.nonneg s
  have hp : (0, (a, 0), v a) ∈ Icc (0:ℝ) c ×ˢ graph key err val d₀ r :=
    ⟨⟨le_rfl, hc⟩, graph_center cv hr (by simpa using hseg 0 ⟨le_rfl, hc⟩)⟩
  obtain ⟨M, hM, ⟨t, z⟩, ⟨ht, hz⟩, hu, hmax⟩ :=
    penalize (U := U) (f := f) (q := q) (isCompact_Icc.prod K)
      (isOpen_Iio.prod ((Metric.isOpen_ball.prod isOpen_Iio).prod isOpen_univ))
      (by unfold f; fun_prop)
      (by unfold q; exact (quad_continuous.comp (by fun_prop)).add (by fun_prop))
      (fun p hp => add_nonneg (quad_nonneg _) (herr hp.2))
      hp (by simp [q, quad])
      (by
        rintro ⟨t, ⟨d, e⟩, v'⟩ ⟨ht, hg⟩ hq hf
        have he : 0 ≤ e := herr hg
        change quad (d - (a + t • h)) + e = 0 at hq
        obtain ⟨hd, rfl⟩ := (add_eq_zero_iff_of_nonneg (quad_nonneg _) he).mp hq
        obtain rfl := sub_eq_zero.mp (quad_eq_zero.mp hd)
        obtain rfl := graph_val cv hg
        refine ⟨lt_of_le_of_ne ht.2 ?_, ⟨hseg _ ht, hr⟩, mem_univ _⟩
        change v a - b * 0 ≤ v (a + t • h) - b * t at hf
        change t ≠ c
        rintro rfl
        linarith only [hf, hviol])
  exact ⟨M, hM, t, ⟨ht.1, hu.1⟩, z, hz, hu.2.1.1, hu.2.1.2,
      fun u hu s hs => @hmax (u, triple key err val s)
        ⟨hu, subset_closure (mem_image_of_mem _ hs)⟩⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private lemma graph_approx {z} (hz : z ∈ graph key err val d₀ r)
    {f : ((E × ℝ) × ℝ) → ℝ} (hf : Continuous f)
    {ep : ℕ → ℝ} (ep_pos : ∀ n, 0 < ep n) (ep_lim : Tendsto ep atTop (𝓝 0)) :
    ∃ x : ℕ → S, Tendsto (triple key err val ∘ x) atTop (𝓝 z) ∧
      ∀ n, f z ≤ f (triple key err val (x n)) + ep n ^ 2 := by
  have chooseX (n) : ∃ s : S, dist (triple key err val s) z ≤ ep n ∧
      f z ≤ f (triple key err val s) + ep n ^ 2 := by
    have hlo : f z - ep n ^ 2 < f z := sub_lt_self _ (pow_pos (ep_pos n) 2)
    obtain ⟨_, ⟨h₁, h₂⟩, s, _, rfl⟩ := mem_closure_iff_nhds.mp hz _
      (inter_mem (Metric.closedBall_mem_nhds z (ep_pos n))
        (hf.continuousAt (lt_mem_nhds hlo)))
    exact ⟨s, h₁, (sub_lt_iff_lt_add.mp h₂).le⟩
  choose x hx hx' using chooseX
  exact ⟨x, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hx ep_lim), hx'⟩

private lemma perturb {a h : E} {b t M e : ℝ} (hM : 0 ≤ M) (he : 0 < e)
    {s y : S} {d : E} {w τ : ℝ}
    (hk : key y = key s + e • d)
    (herr : err y ≤ err s + e * w)
    (hmax : barrier a h b M (t + e * τ) (triple key err val y)
      ≤ barrier a h b M t (triple key err val s) + e ^ 2) :
    (val y - val s) / e ≤ b * τ +
      M * slope (key s - (a + t • h)) (d - τ • h) + M * w +
      e * (1 + M * quad (d - τ • h)) := by
  have shift :
      key y - (a + (t + e * τ) • h) = key s - (a + t • h) + e • (d - τ • h) := by
    rw [hk, add_smul, mul_smul, smul_sub]; abel
  simp only [barrier, triple, shift, quad_shift] at hmax
  rw [div_le_iff₀ he]
  linear_combination hmax + M * herr

/-- A strict lower bound on contact gradients gives local propagation. -/
public theorem propagate (cv : Centering key err val v) (h : E) (b : ℝ)
    (bound : ∀ᶠ C : Contact key err val in comap Contact.point (𝓝 (d₀,0)), b < C.grad h) :
    ∃ V ∈ 𝓝 d₀, ∀ (a : E) (c : ℝ), 0 ≤ c →
      (∀ t ∈ Icc (0:ℝ) c, a + t • h ∈ V) →
      v a + b * c ≤ v (a + c • h) := by
  obtain ⟨_, hU, hbnd⟩ := bound
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r, ⟨hr, hrR⟩, K⟩ := graph_compact cv d₀ hR
  refine ⟨_, Metric.ball_mem_nhds _ hr, ?_⟩
  intro a c hc hseg
  by_contra! hviol
  obtain ⟨M, hM, t, ⟨ht, htc⟩, z, hz, hzk, hze, maximal⟩ :=
    interior_max cv hr K hc hseg hviol
  let ep (n : ℕ) := (1:ℝ) / (n+1:ℝ)
  have ep_pos (n) : 0 < ep n := by unfold ep; positivity
  have ep_lim : Tendsto ep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

  obtain ⟨x, hx, hscore⟩ := graph_approx (f := barrier a h b M t) hz (by
    unfold barrier
    exact (by fun_prop : Continuous (fun z : (E × ℝ) × ℝ => z.2 - b*t)).sub
      (continuous_const.mul ((quad_continuous.comp (by fun_prop)).add (by fun_prop)))) ep_pos ep_lim
  have keylim : Tendsto (key ∘ x) atTop (𝓝 z.1.1) := hx.fst_nhds.fst_nhds
  have errlim : Tendsto (err ∘ x) atTop (𝓝 z.1.2) := hx.fst_nhds.snd_nhds
  let grad := M • slope (z.1.1 - (a + t • h))
  have test (y : ℕ → S) (d : E) (w τ : ℝ) (hτ : 0 ≤ τ)
      (hk : ∀ᶠ n in atTop, key (y n) = key (x n) + ep n • d)
      (herr : ∀ᶠ n in atTop, err (y n) ≤ err (x n) + ep n * w) :
      Up (fun n => (val (y n)-val (x n)) / ep n)
        (b * τ + grad (d - τ • h) + M * w) := by
    have stepLim : Tendsto (fun n => b * τ +
        M * slope (key (x n) - (a + t • h)) (d - τ • h) + M * w +
        ep n * (1 + M * quad (d - τ • h))) atTop
        (𝓝 (b * τ + grad (d - τ • h) + M * w)) := by
      rw [← add_zero (_ + M * w)]
      exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((slope_continuous _).continuousAt.tendsto.comp (keylim.sub_const _)))).add_const _).add
        (by simpa using ep_lim.mul_const (1 + M * quad (d - τ • h)))

    have tlim : Tendsto (fun n => t + ep n * τ) atTop (𝓝 t) := by
      simpa using (ep_lim.mul_const τ).const_add t
    have klim : Tendsto (fun n => key (x n) + ep n • d) atTop (𝓝 z.1.1) := by
      simpa using keylim.add (ep_lim.smul_const d)
    have elim : Tendsto (fun n => err (x n) + ep n * w) atTop (𝓝 z.1.2) := by
      simpa using errlim.add (ep_lim.mul_const w)
    apply (Up.tendsto stepLim).mono
    filter_upwards [hk, herr, tlim.eventually (gt_mem_nhds htc),
      klim.eventually (Metric.isOpen_ball.mem_nhds hzk),
      elim.eventually (gt_mem_nhds hze)] with n key_eq err_le t_hi key_mem err_small
    exact perturb hM (ep_pos n) key_eq err_le
      ((maximal _ ⟨add_nonneg ht (mul_nonneg (ep_pos n).le hτ), le_of_lt t_hi⟩ _
        ⟨key_eq ▸ Metric.ball_subset_closedBall key_mem, err_le.trans (le_of_lt err_small)⟩).trans
        (hscore n))
  let C : Contact key err val := {
    point := z.1, tends := hx.fst_nhds
    x, ep, ep_pos, ep_lim, grad, fee := M, fee_nonneg := hM
    test y d w hk herr := by simpa using test y d w 0 le_rfl hk herr
  }

  have hb : b < grad h := by
    apply @hbnd C
    apply hRU
    rw [Metric.mem_ball, Prod.dist_eq]
    apply lt_trans _ hrR
    refine max_lt hzk ?_
    have he0 := ge_of_tendsto' errlim (fun _ => cv.nonneg _)
    change dist z.1.2 (0:ℝ) < r
    simpa [Real.dist_eq, abs_of_nonneg he0] using hze
  have hs : (0:ℝ) ≤ b + -grad h := by
    simpa using (test x 0 0 1 zero_le_one (by simp) (by simp)).le_of_ge
      (b := 0) (by simp)
  exact (not_lt_of_ge (by linarith only [hs] : grad h ≤ b)) hb

@[expose] public section

/-- Forward lower slope; expressed using increments. -/
def Forward (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ b < r, ∀ᶠ t in 𝓝[>] (0:ℝ), t * b ≤ f t

namespace Forward

variable {f g : ℝ → ℝ} {p q : ℝ}

lemma weaken (hf : Forward f p) (h : q ≤ p) : Forward f q :=
  fun _ hb => hf _ (hb.trans_le h)

lemma add (hf : Forward f p) (hg : Forward g q) : Forward (fun t => f t + g t) (p+q) := by
  intro b hb
  obtain ⟨x, hx, hx'⟩ := exists_between (sub_lt_iff_lt_add.mpr hb)
  filter_upwards [hf _ hx', hg (b-x) (by linarith)] with t htf htg
  linear_combination htf + htg

lemma smul_pos (hf : Forward f p) {k : ℝ} (hk : 0 < k) :
    Forward (fun t => k * f t) (k*p) := by
  intro b hb
  filter_upwards [hf (b/k) ((div_lt_iff₀' hk).mpr hb)] with t ht
  rw [← mul_div_assoc] at ht
  exact (div_le_iff₀' hk).mp ht

lemma chord (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ Ico (0:ℝ) c, Forward (fun s => f (t+s) - f t) p) :
    c * p ≤ f c - f 0 := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  rw [← le_div_iff₀' hc]
  by_contra! hlt
  obtain ⟨b, hb, hbp⟩ := exists_between hlt
  obtain ⟨m, ⟨hm, hmc⟩, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc.le)
      (show Continuous (fun t => f t - t*b) from by fun_prop).continuousOn
  have hm' : m < c := lt_of_le_of_ne hmc (by
    rintro rfl
    have : f 0 - 0*b ≤ f m - m*b := hmax (left_mem_Icc.mpr hc.le)
    linarith only [this, (div_lt_iff₀ hc).mp hb])
  obtain ⟨b', hbb', hb'p⟩ := exists_between hbp
  obtain ⟨t, ht, ht0, htc⟩ := ((h m ⟨hm, hm'⟩ b' hb'p).and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (sub_pos.mpr hm')))).exists
  have hs : f (m+t) - (m+t)*b ≤ f m - m*b :=
    hmax ⟨add_nonneg hm ht0.le, by linarith only [htc]⟩
  linarith only [ht, hs, mul_lt_mul_of_pos_left hbb' ht0]

end Forward

/-- Read off a forward lower or upper slope by applying propagation
in the positive or negative direction respectively. -/
lemma forward_of_contacts (cv : Centering key err val v) (h : E) {σ p : ℝ}
    (hs : σ = 1 ∨ σ = -1)
    (bound : ∀ b < p, ∀ᶠ C : Contact key err val in comap Contact.point (𝓝 (d₀,0)),
      b < C.grad (σ • h)) :
    Forward (fun t => σ * (v (d₀ + t • h) - v d₀)) p := by
  intro b hb
  obtain ⟨V, hV, hprop⟩ := propagate cv _ _ (bound b hb)
  have lim : Tendsto (fun t : ℝ => d₀ + t • h) (𝓝 0) (𝓝 d₀) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (ht.smul_const h).const_add d₀
  obtain ⟨ε, hε, hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (lim hV)
  filter_upwards [Ioc_mem_nhdsGT hε] with t ht
  have hseg : ∀ s ∈ Icc (0:ℝ) t, d₀ + s • h ∈ V := fun s hs =>
    hε' (show s ∈ Metric.closedBall 0 ε from by
      simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg hs.1] using hs.2.trans ht.2)
  rcases hs with rfl | rfl
  · simp only [one_smul] at hprop
    linarith only [hprop d₀ t ht.1.le hseg]
  · have he (s : ℝ) : d₀ + t • h + s • ((-1:ℝ) • h) = d₀ + (t-s) • h := by
      rw [neg_smul, one_smul, smul_neg, sub_smul]; abel
    have hseg' : ∀ s ∈ Icc (0:ℝ) t, d₀ + t • h + s • ((-1:ℝ) • h) ∈ V := by
      intro s hs
      rw [he]
      exact hseg _ ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have := hprop _ t ht.1.le hseg'
    rw [he, sub_self, zero_smul, add_zero] at this
    linarith only [this]

end

end OAI.NumberTheory.BSD.C09.Derivative
