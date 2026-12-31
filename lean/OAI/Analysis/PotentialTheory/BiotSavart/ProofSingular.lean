module

public import OAI.Analysis.PotentialTheory.BiotSavart.KernelProof.ProofConv

/-! # Differentiating the convolution

The main case: input continuous and controlled by a power of the distance
to the observer. The power can be zero if kernel order >1. At order =1 this
means Hölder continuity after subtracting a constant.

We approximate on balls of radius `r/4` around the observer by smooth
functions (tail convolutions). Value accuracy `o(r)` follows directly by
the local power bound; the derivative of the approximation converges by
dominated convergence, using the shift representation `conv_shift`.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

public noncomputable section

open Set Metric _root_.MeasureTheory Filter
open scoped Topology ContDiff

namespace BiotSavart.KernelProof

open scoped FastNormed FastVector

attribute [local instance] shell kernel convolution

section Approximation
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def cone (x : X) : Set (ℝ × X) := {p | 0 < p.1 ∧ dist p.2 x ≤ p.1 / 4}

private abbrev conical (x : X) := 𝓝[cone x] (0, x)

omit [NormedSpace ℝ X] in
private theorem cone_small {x : X} {L : ℝ} (hL : 0 < L) :
    ∀ᶠ p in conical x, p ∈ cone x ∧ p.1 < L :=
  (eventually_mem_nhdsWithin).and
    ((continuous_fst.continuousWithinAt).eventually (gt_mem_nhds hL))

private theorem derivative_of_approx {f : X → Y} {x : X} {A : X →L[ℝ] Y}
    (g : ℝ → X → Y) (G : ℝ → X → X →L[ℝ] Y)
    (hg : ∀ r > 0, ∀ z, HasFDerivAt (g r) (G r z) z)
    (he : ∀ η > 0, ∀ᶠ p in conical x, ‖f p.2 - g p.1 p.2‖ ≤ η * p.1)
    (hG : Tendsto (fun p => G p.1 p.2) (conical x) (𝓝 A)) :
    HasFDerivAt f A x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hη : 0 < ε / 9 := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.mp
    ((he _ hη).and (hG.eventually (closedBall_mem_nhds _ hη)))
  filter_upwards [ball_mem_nhds x (show 0 < δ / 4 by positivity)] with y hy
  by_cases hxy : y = x
  · simp [hxy]
  let r := 4 * dist y x
  have hr : 0 < r := mul_pos (by norm_num) (dist_pos.mpr hxy)
  have hr' : r < δ := by linarith only [mem_ball.mp hy]
  have hh (z) (hz : z ∈ closedBall x (r / 4)) :
      ‖f z - g r z‖ ≤ ε / 9 * r ∧ ‖G r z - A‖ ≤ ε / 9 := by
    rw [← dist_eq_norm (G r z)]
    apply h (a := (r, z))
    refine ⟨?_, hr, hz⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [abs_of_pos hr] using hr',
      (mem_closedBall.mp hz).trans_lt (by linarith only [hr', hr])⟩
  have hx := mem_closedBall_self (x := x) (show 0 ≤ r / 4 by positivity)
  have hy' : y ∈ closedBall x (r / 4) := mem_closedBall.mpr (by simp [r])
  have hrem := (convex_closedBall x (r / 4)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ => (hg r hr z).hasFDerivWithinAt) (fun z hz => (hh z hz).2) hx hy'
  rw [show f y - f x - A (y - x) =
    ((f y - g r y) - (f x - g r x)) + (g r y - g r x - A (y - x)) by abel]
  exact (norm_add_le ..).trans ((add_le_add
    ((norm_sub_le ..).trans (add_le_add (hh y hy').1 (hh x hx).1)) hrem).trans_eq
      (by rw [← dist_eq_norm]; dsimp only [r]; ring))

end Approximation

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s C : ℝ} {K : ℝ → V d → E →L[ℝ] F} {f : V d → E} {L : ℝ}
  {x : V d} {B α : ℝ}

section Differentiation

variable [NeZero d]

/-- Convergence in a shrinking neighborhood. The cone aperture is tied to the
inner cutoff radius: for offset `y` reached by the kernel, moving the observer
costs at most a factor two on distances in the power bound for the source.
After shifting as in `ProofConv`, we have integrable domination. -/
private theorem tail_limit (h : RieszBound s C K) (hL : 0 < L)
    (hs : 0 < s + α) (hα : 0 ≤ α) (hf : Continuous f)
    (hg : ∀ y ∈ closedBall x L, ‖f y‖ ≤ B * dist x y ^ α) :
    Tendsto (fun p => kconv (kernelTail K L p.1) f p.2)
      (conical x) (𝓝 (kconv (K L) f x)) := by
  have hB := growth_nonneg hL hg
  have hC := h.pos
  have hw := (major_ball hs hL (0 : V d)).mul
    (show 0 ≤ 2 * C * (B * 2 ^ α) by positivity)
  simp only [conv_shift]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hw.int ?_
  · exact Eventually.of_forall fun _ =>
      ((h.tail_smooth ..).continuous.clm_apply
        (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · filter_upwards [cone_small hL] with ⟨r, z⟩ ⟨⟨hr, hz⟩, hr'⟩
    dsimp only at *
    filter_upwards [volume.ae_ne 0] with y hy
    by_cases ht : kernelTail K L r y = 0
    · rw [ht, zero_apply, norm_zero]; exact hw.nonneg y
    have hlo := lt_of_not_ge fun h' => ht (h.tail_zero (.inr hr'.le) h')
    have hhi := le_of_not_gt fun h' => ht (h.tail_far hr hr'.le h')
    have htri : dist x (z - y) ≤ 2 * ‖y‖ := calc
      _ ≤ dist x z + dist z (z - y) := dist_triangle ..
      _ ≤ _ := by
        rw [dist_comm x z, dist_eq_norm z (z - y), sub_sub_cancel]
        linarith only [hz, hlo]
    have hz' : z - y ∈ closedBall x L :=
      mem_closedBall'.mpr (htri.trans (by linarith only [hhi, hL]))
    rw [weight_mem (mem_closedBall_zero_iff.mpr (hhi.trans (by linarith only [hL]))),
      dist_zero_left]
    apply apply_power (norm_pos_iff.mpr hy) (tail_size h L r y)
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (norm_nonneg y)]
    exact (hg _ hz').trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg htri hα) hB)
  · filter_upwards [volume.ae_ne 0] with y hy
    have hc : Continuous (fun p : ℝ × V d => K L y (f (p.2 - y))) :=
      (K L y).continuous.comp (hf.comp (continuous_snd.sub continuous_const))
    refine (show Tendsto _ (conical x) _ from hc.continuousWithinAt).congr' ?_
    filter_upwards [cone_small (norm_pos_iff.mpr hy)] with p ⟨⟨hr, _⟩, hy'⟩
    rw [kernelTail, Pi.sub_apply, h.far hr (show 3 * p.1 / 8 < ‖y‖ by linarith only [hy', hr]),
      sub_zero]

omit [NeZero d] in
private theorem tail_deriv (h : RieszBound s C K)
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) {r} (hr : 0 < r) (x) :
    HasFDerivAt (kconv (kernelTail K L r) f)
      (kconv (kernelTail (fun L => kd (K L)) L r) f x) x := by
  obtain ⟨ht, ht'⟩ := h.fderiv_tail_conv hf hc hr
  rw [← ht']
  exact (ht.differentiable (by simp) x).hasFDerivAt

private theorem growth_deriv (h : RieszBound s C K)
    (hs : 0 < s) (hα : 0 ≤ α) (hs' : 1 < s + α) (hL : 0 < L)
    (hf : Continuous f) (hg : ∀ y ∈ closedBall x L, ‖f y‖ ≤ B * dist x y ^ α) :
    HasFDerivAt (kconv (K L) f) (kconv (kd (K L)) f x) x := by
  refine derivative_of_approx _ _ (fun _ hr => tail_deriv h hf (.inl hL) hr) ?_
    (tail_limit h.kd hL (by linarith only [hs']) hα hf hg)
  intro η hη
  let c := shellC d * C * ((1 / 2 : ℝ) ^ s / s) * B
  have hp : 0 < s + α - 1 := sub_pos.mpr hs'
  have ht : Tendsto (fun p => c * p.1 ^ (s + α - 1)) (conical x) (𝓝 0) := by
    simpa [ContinuousWithinAt, Real.zero_rpow hp.ne'] using
      (show ContinuousWithinAt (fun p => c * p.1 ^ (s + α - 1)) (cone x) (0, x)
        from continuousWithinAt_const.mul
          (continuous_fst.continuousWithinAt.rpow_const (.inr hp.le)))
  filter_upwards [cone_small hL, ht.eventually (gt_mem_nhds hη)]
    with ⟨r, z⟩ ⟨⟨hr, hz⟩, hr'⟩ hc
  dsimp only at *
  rw [h.split_conv hs hf (.inl hL) hr, Pi.add_apply, add_sub_cancel_right]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc.le hr.le)
  rw [mul_assoc, Real.rpow_sub_one hr.ne', div_mul_cancel₀ _ hr.ne',
    Real.rpow_add hr]
  have ha : ∀ y ∈ closedBall z (1 / 2 * r), ‖f y‖ ≤ B * r ^ α := by
    intro y hy
    have hd := (dist_triangle x z y).trans (add_le_add
      (by rwa [dist_comm x z] : dist x z ≤ r / 4) (mem_closedBall'.mp hy))
    have hd' := hd.trans (show _ ≤ r by linarith only [hr])
    exact (hg y (mem_closedBall'.mpr (hd'.trans hr'.le))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd' hα) (growth_nonneg hL hg))
  refine (h.norm_conv_le hs (by positivity) (.inl ⟨hr, by linarith only [hr]⟩) ha).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hr.le]
  dsimp only [c]
  ring

end Differentiation

/-- With compact source we may work with a (very large) cutoff. -/
private theorem conv_large (h : RieszBound s C K) (hL : L ≤ 0)
    (hc : HasCompactSupport f) (x) :
    ∀ᶠ R in atTop, kconv (K L) f =ᶠ[𝓝 x] kconv (K R) f := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall x
  filter_upwards [eventually_ge_atTop (4 * (1 + r))] with R hR
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with z hz
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  by_cases hy : f y = 0
  · rw [hy, map_zero, map_zero]
  have hzy : ‖z - y‖ ≤ R / 4 := by
    rw [← dist_eq_norm]
    exact (dist_triangle z x y).trans ((add_le_add (mem_closedBall.mp hz)
      (mem_closedBall'.mp (hr (subset_tsupport f hy)))).trans (by linarith only [hR]))
  rw [h.near_le hzy, h.near (.inl hL)]

private theorem gain_deriv [NeZero d] (h : RieszBound s C K)
    (hs : 1 < s) (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f) (x) :
    HasFDerivAt (kconv (K L) f) (kconv (kd (K L)) f x) x := by
  have cut {R} (hR : 0 < R) :
      HasFDerivAt (kconv (K R) f) (kconv (kd (K R)) f x) x := by
    obtain ⟨A, hA⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hf.continuousOn
    apply growth_deriv h (zero_lt_one.trans hs) le_rfl ((add_zero s).symm ▸ hs) hR hf (B := A)
    simpa using hA
  rcases lt_or_ge 0 L with hL | hL
  · exact cut hL
  · have hc := hc.resolve_left hL.not_gt
    obtain ⟨R, hR, h₁, h₂⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((conv_large h hL hc x).and (conv_large h.kd hL hc x))).exists
    rw [h₂.self_of_nhds]
    exact (cut hR).congr_of_eventuallyEq h₁

/-! # Logarithmic and Hölder estimates

At any scale `r`, approximate the derivative by a tail convolution.
The short-range remainder is estimated by canceling a constant.

* The tail value is estimated with only amplitude bounds on input and
  logarithmic cost.
* The tail's Lipschitz constant is estimated with Hölder bounds on input
  (cancel a constant again).
-/

variable {D r t : ℝ} [NeZero d]

section Constants

theorem singular_pos (hc : 0 < C) : 0 < singularC d C := by
  have : 0 < shellC d := shellC_pos
  unfold singularC
  positivity

theorem budget (hc : 1 ≤ C) {a : ℝ} {k : ℕ}
    (ha : a ≤ 2 ^ 21) (hk : k ≤ 4) :
    a * C ^ k * shellC d ≤ singularC d C := by
  have hC := (zero_lt_one.trans_le hc).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ha (pow_le_pow_right₀ hc hk) (pow_nonneg hC _) (by positivity)) shellC_pos.le

theorem log_good (hr : 0 < r) (hD : r ≤ D) :
    0 ≤ 1 + Real.log (D / r) :=
  add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hr).mpr hD))

end Constants

section LocalEstimate

omit [NeZero d] in
/-- To differentiate the convolution, one may first subtract a constant. -/
private theorem cancel {κ : V d → E →L[ℝ] F} (hκ : LocallyIntegrable κ volume)
    (hc : HasCompactSupport κ) (hf : Continuous f) (c : E) {A : V d →L[ℝ] F}
    (h : HasFDerivAt (kconv κ (fun y => f y - c)) A x) :
    HasFDerivAt (kconv κ f) A x := by
  have e : kconv κ (fun y => f y - c) = fun z => kconv κ f z - ∫ y, κ y c := by
    funext z
    rw [← conv_shift κ (fun _ => c) z]
    simp only [kconv, map_sub]
    exact integral_sub (pos_int hκ hf (.inl hc) z) (pos_int hκ continuous_const (.inl hc) z)
  rwa [e, hasFDerivAt_sub_const_iff] at h

omit [NeZero d] in
private theorem kd_zero (h : RieszBound 1 C K) :
    RieszBound 0 (64 * C ^ 2) (fun L => kd (K L)) := by
  simpa only [sub_self] using h.kd

private def Osc (f : V d → E) (x : V d) (r α B : ℝ) :=
  ∀ y ∈ closedBall x r, dist (f x) (f y) ≤ B * dist x y ^ α

omit [NeZero d] [NormedSpace ℝ E] in
private theorem Osc.growth (hg : Osc f x r α B) (y) (hy : y ∈ closedBall x r) :
    ‖f y - f x‖ ≤ B * dist x y ^ α := by
  rw [← dist_eq_norm, dist_comm (f y)]
  exact hg y hy

omit [NormedSpace ℝ E] in
private theorem Osc.nonneg (hg : Osc f x r α B) (hr : 0 < r) : 0 ≤ B :=
  growth_nonneg hr hg.growth

/-- Approximate the derivative by a tail. The local part uses cancellation:
subtract `f x` to start with, so `growth_deriv` applies. -/
private theorem approx (h : RieszBound 1 C K)
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f)
    (hα : 0 < α) (hg : Osc f x r α B) (ht : Split L r t) :
    DifferentiableAt ℝ (kconv (K L) f) x ∧
    dist (fderiv ℝ (kconv (K L) f) x)
      (kconv (kernelTail (fun L => kd (K L)) L t) f x) ≤
        64 * C ^ 2 * shellC d * ((r ^ α / α) * B) := by
  have hgt : Osc f x t α B := fun y hy => hg y (closedBall_subset_closedBall ht.le hy)
  have hsub := hf.sub (continuous_const (y := f x))
  have hd := cancel (h.locallyIntegrable zero_lt_one t) (h.hasCompactSupport ht.pos) hf (f x)
    (growth_deriv h zero_lt_one hα.le (lt_add_of_pos_right _ hα) ht.pos hsub hgt.growth)
  rw [h.split_conv zero_lt_one hf hc ht.pos]
  have hd' := hd.add (tail_deriv h hf hc ht.pos x)
  refine ⟨hd'.differentiableAt, ?_⟩
  rw [hd'.fderiv, dist_eq_norm, add_sub_cancel_right]
  simpa only [zero_add, mul_comm (shellC d) (64 * C ^ 2), mul_assoc _ (r ^ α / α)] using
    growth_bound (kd_zero h) (by simpa using hα) ht.rpos
      (.inl ⟨ht.pos, le_trans (by linarith only [ht.pos]) ht.le⟩) hg.growth

end LocalEstimate

section Hölder

private theorem far_estimate (h : RieszBound (-1) C K)
    (hα : α ∈ Ioo (0 : ℝ) 1) (ht : Split L r t)
    (hg : ∀ y, ‖f y‖ ≤ B * dist x y ^ α) :
    ‖kconv (kernelTail K L t) f x‖ ≤
      8 * C * shellC d * ((r ^ (α - 1) / (1 - α)) * B) := by
  have hr := ht.rpos
  have hB := growth_nonneg hr (fun y _ => hg y)
  have hs : -1 + α < 0 := by simpa using add_lt_add_right hα.2 (-1)
  have hC := h.pos
  have hw := (major_far hs (show 0 < r / 4 by positivity) x).mul
    (show 0 ≤ 2 * C * B by positivity)
  refine (hw.bound_on x ?_).trans ?_
  · intro y hy hne
    have hym : y ∈ (ball x (r / 4))ᶜ := by
      rw [mem_compl_iff, mem_ball', dist_eq_norm, not_lt]
      exact ht.inner h (interaction hne).2
    rw [weight_mem hym]
    refine apply_power (dist_pos.mpr hy) ?_ (hg y)
    rw [dist_eq_norm]
    exact tail_size h _ _ _
  · rw [show -1 + α = α - 1 by ring, neg_sub]
    have he : (r / 4) ^ (α - 1) ≤ 4 * r ^ (α - 1) := by
      rw [Real.rpow_sub_one (by positivity), Real.rpow_sub_one hr.ne',
        div_div_eq_mul_div, mul_comm _ 4, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (div_le_self hr.le (by norm_num)) hα.1.le) hr.le)
        (by norm_num)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right he (sub_nonneg.mpr hα.2.le)) shellC_pos.le)
      (by positivity)).trans_eq ?_
    ring

private theorem tail_lipschitz (h : RieszBound 0 C K)
    (hf : Continuous f) (hL : 0 < L) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ x y, dist (f x) (f y) ≤ B * dist x y ^ α)
    (ht : Split L r t) (x y) :
    let g := kconv (kernelTail K L t) f
    dist (g x) (g y) ≤
      8 * (64 * C ^ 2) * shellC d * ((r ^ (α - 1) / (1 - α)) * B) * dist x y := by
  intro g
  rw [dist_eq_norm, dist_eq_norm]
  apply convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (tail_deriv h hf (.inl hL) ht.pos z).differentiableAt)
    _ (mem_univ _) (mem_univ _)
  intro z _
  have hg : Continuous (fun y => f y - f z) := hf.sub continuous_const
  have hd := tail_deriv h hg (.inl hL) ht.pos z
  rw [(cancel ((h.tail_smooth ..).continuous.locallyIntegrable)
    ((h.hasCompactSupport hL).sub (h.hasCompactSupport ht.pos)) hf (f z) hd).fderiv]
  have hgz (y) : ‖f y - f z‖ ≤ B * dist z y ^ α := by
    rw [← dist_eq_norm, dist_comm (f y)]
    exact hB z y
  have h' := h.kd
  rw [zero_sub] at h'
  exact far_estimate h' hα ht hgz

private theorem total {S U : ℝ} (hU : 2 * U ≤ S) (hB : 0 ≤ B)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) :
    U * ((r ^ α / α) * B) + S * ((r ^ (α - 1) / (1 - α)) * B) * r +
      U * ((r ^ α / α) * B) ≤ S / (α * (1 - α)) * B * r ^ α := by
  have := hα.1
  have := sub_pos.mpr hα.2
  rw [add_right_comm, ← add_mul, ← two_mul, Real.rpow_sub_one hr.ne']
  refine (add_le_add (mul_le_mul_of_nonneg_right hU (by positivity)) le_rfl).trans_eq ?_
  field_simp
  ring

private theorem schauder_fixed_point_dist (h : RieszBound 1 C K)
    (hf : Continuous f) (hc : 0 < L ∨ HasCompactSupport f)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hB : ∀ x y, dist (f x) (f y) ≤ B * dist x y ^ α)
    (x y) :
    dist (fderiv ℝ (kconv (K L) f) x) (fderiv ℝ (kconv (K L) f) y) ≤
      singularC d C / (α * (1 - α)) * B * dist x y ^ α := by
  wlog hL : 0 < L generalizing L
  · have hc := hc.resolve_left hL
    obtain ⟨R, hR, hx, hy⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((conv_large h (not_lt.mp hL) hc x).and (conv_large h (not_lt.mp hL) hc y))).exists
    rw [hx.fderiv_eq, hy.fderiv_eq]
    exact this (.inl hR) hR
  by_cases hxy : x = y
  · simp [hxy, Real.zero_rpow hα.1.ne']
  have hr := dist_pos.mpr hxy
  obtain ⟨t, ht⟩ := exists_split L hr
  have hg (z) : Osc f z (dist x y) α B := fun _ _ => hB _ _
  have ha (z) := (approx h hf hc hα.1 (hg z) ht).2
  have hl := tail_lipschitz (kd_zero h) hf hL hα hB ht x y
  dsimp only at hl
  rw [show 8 * (64 * (64 * C ^ 2) ^ 2) = 2 ^ 21 * C ^ 4 by ring] at hl
  refine (dist_triangle4 ..).trans ((add_le_add (add_le_add (ha x) hl)
    ((dist_comm ..).trans_le (ha y))).trans
      (total (S := singularC d C) ?_ ((hg x).nonneg hr) hα hr))
  rw [← mul_assoc, ← mul_assoc]
  exact budget h.one_le (by norm_num) (by decide)

end Hölder

omit [NeZero d] [NormedSpace ℝ E] in
private theorem continuous_of_holder (hα : 0 < α)
    (hB : ∀ x y, dist (f x) (f y) ≤ B * dist x y ^ α) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => hB _ _) ?_
  have h : Continuous (fun y => B * dist y x ^ α) :=
    continuous_const.mul ((continuous_id'.dist continuous_const).rpow_const (fun _ => .inr hα.le))
  simpa [Real.zero_rpow hα.ne'] using h.tendsto x

omit [NeZero d] in
private theorem singular : RieszTheory.Singular C K where
  gain_conv h hs _ hf _ hc := by
    have hd := gain_deriv h hs hf hc
    have he := funext fun x => (hd x).fderiv
    rw [contDiff_one_iff_fderiv, he]
    exact ⟨⟨fun x => (hd x).differentiableAt,
      (h.kd.contDiff_conv (n := 0) (sub_pos.mpr hs)
        (by simpa [contDiff_zero]) hc).continuous⟩, rfl⟩
  log_bound h f hf L _ _ x hsees hr hD _ hA _ hα _ hb := by
    have hg : Osc _ x _ _ _ := hb
    obtain ⟨t, ht⟩ := exists_split L hr
    obtain ⟨hd, hb⟩ := approx h hf (sees_compact hsees) hα hg ht
    refine ⟨hd, ?_⟩
    have hB := hg.nonneg hr
    have hS : 64 * C ^ 2 * shellC d ≤ singularC d C := budget h.one_le (by norm_num) (by decide)
    rw [mul_add, add_comm]
    rw [← dist_zero_right]
    apply le_trans (dist_triangle _ (kconv (kernelTail (fun L => kd (K L)) L t) f x) 0)
    rw [dist_zero_right]
    refine add_le_add (hb.trans (mul_le_mul_of_nonneg_right hS (by positivity))) ?_
    have hA0 := (norm_nonneg _).trans (hA x (mem_closedBall_self (hr.le.trans hD)))
    refine (log_tail (kd_zero h) ht hf hD hsees hA 0).norm_le.trans ?_
    rw [mul_assoc _ (1 + _), ← mul_assoc _ 64]
    exact mul_le_mul_of_nonneg_right (budget h.one_le (by norm_num) (by decide))
      (mul_nonneg (log_good hr hD) hA0)
  schauder_fixed_point h f L hc α hα B hB := by
    have hf := continuous_of_holder hα.1 hB
    have hd := schauder_fixed_point_dist h hf hc hα hB
    obtain ⟨t, ht⟩ := exists_split L zero_lt_one
    exact ⟨contDiff_one_iff_fderiv.mpr ⟨
      fun x => (approx h hf hc hα.1 (fun _ _ => hB x _) ht).1,
      continuous_of_holder hα.1 hd⟩, hd⟩

end BiotSavart.KernelProof

namespace BiotSavart

open KernelProof

theorem rieszTheory : RieszTheory where
  radial := shell
  kernel _ _ _ := kernel
  conv _ _ := convolution
  singular _ _ := singular

end BiotSavart

end

end OAI.Analysis.PotentialTheory
