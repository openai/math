module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Turning pressure drops into a bound by differentiation

The activation inequality uses a finite set `ι` of intercepts to perturb. A downward shift
in the direction `a v` corresponds to charging the gain available at a finite place `v`.
A downward shift in a common diagonal direction corresponds to an archimedean penalty for
powers of the input variables. A product formula compares the associated changes in cost.
Here we give the differential argument, abstracted from the tensors. The derivative exists
after a simultaneous small perturbation of the intercepts.

We can't just assume the cost function convex: e.g., the pressures of "dummy" masks
subtracted from total pressure are themselves convex in intercepts. Crucially we do have
convexity in the common diagonal direction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter MeasureTheory Set
open scoped NNReal Topology

variable {ι : Type}

/-- `C x t` denotes `B` with all facets lowered by `t`, agreeing in the perturbation region Ω.
This is convex for lowering arbitrarily far, including outside that region. -/
structure Lowering (Ω : Set (ι → ℝ)) (B : (ι → ℝ) → ℝ) (C : (ι → ℝ) → ℝ → ℝ) : Prop where
  mono : MonotoneOn B Ω
  convex (x) (hx : x ∈ Ω) : ConvexOn ℝ (Ici 0) (C x)
  agrees {x y} {t : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (ht : 0 ≤ t)
    (hxy : ∀ i, y i = x i - t) : C x t = B y

variable {Ω : Set (ι → ℝ)} {B : (ι → ℝ) → ℝ} {C : (ι → ℝ) → ℝ → ℝ}

section

variable [Fintype ι]

private lemma entry_le_norm (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- Monotonicity and diagonal convexity imply local Lipschitzness. -/
private lemma lipschitz (h : Lowering Ω B C) {r : ℝ} (hr : 0 < r)
    (hΩ : {x | ‖x‖ ≤ 4 * r} ⊆ Ω) :
    ∃ K, LipschitzOnWith K B (Metric.ball 0 r) := by
  let hi : ι → ℝ := fun _ => 4 * r
  let lo : ι → ℝ := fun _ => -(4 * r)
  have hn : 0 ≤ 4 * r := by positivity
  have hhi : hi ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
    (by simp only [hi, Real.norm_eq_abs, abs_of_nonneg hn, le_refl]))
  have hlo : lo ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
    (by simp only [lo, Real.norm_eq_abs, abs_neg, abs_of_nonneg hn, le_refl]))
  have hdiff : 0 ≤ B hi - B lo :=
    sub_nonneg.mpr (h.mono hlo hhi fun _ => neg_le_self hn)
  let K : ℝ≥0 := ⟨(B hi - B lo) / r, div_nonneg hdiff hr.le⟩
  have key (x y : ι → ℝ) (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
      B x - B y ≤ K * dist x y := by
    by_cases e : x = y
    · simp [e]
    let t := dist x y
    have ht : 0 < t := dist_pos.mpr e
    have ht' : t ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    have hx' : x ∈ Ω := hΩ (show ‖x‖ ≤ _ by linarith)
    have hy' : y ∈ Ω := hΩ (show ‖y‖ ≤ _ by linarith)
    -- From x, take the secant r up, t down
    let z := fun i => x i + r
    let w := fun i => x i - t
    have hz : z ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun i => by
      rw [Real.norm_eq_abs]; dsimp only [z]
      obtain ⟨_, _⟩ := abs_le.mp (entry_le_norm x i)
      rw [abs_le]; constructor <;> linarith)
    have hw : w ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun i => by
      rw [Real.norm_eq_abs]; dsimp only [w]
      obtain ⟨_, _⟩ := abs_le.mp (entry_le_norm x i)
      rw [abs_le]; constructor <;> linarith)
    have hrt : 0 ≤ r + t := (add_pos hr ht).le
    have hs := (h.convex _ hz).slope_mono_adjacent
      self_mem_Ici (mem_Ici.mpr hrt) hr (lt_add_of_pos_right _ ht)
    rw [h.agrees hz hz le_rfl (by simp), h.agrees hz hx' hr.le (by simp [z]),
      h.agrees hz hw hrt (by intro; dsimp [w, z]; ring),
      sub_zero, add_sub_cancel_left] at hs
    have hwy := h.mono hw hy' fun i => by
      apply sub_le_iff_le_add'.mpr
      rw [← sub_le_iff_le_add]
      simpa only [Pi.sub_apply, t, dist_eq_norm] using le_of_abs_le (entry_le_norm (x - y) i)
    apply (sub_le_sub_left hwy _).trans
    apply (div_le_iff₀ ht).mp
    rw [← neg_sub, neg_div]
    apply (neg_le_neg hs).trans
    rw [← neg_div, neg_sub]
    refine div_le_div_of_nonneg_right (sub_le_sub (h.mono hz hhi ?_) (h.mono hlo hx' ?_)) hr.le
    · intro i; unfold z hi
      linarith [le_of_abs_le (entry_le_norm x i)]
    · intro i; unfold lo
      linarith [(abs_le.mp (entry_le_norm x i)).1]
  refine ⟨K, .of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x y hx hy, by rw [dist_comm]; exact key y x hy hx⟩

end

variable [Finite ι]

private lemma differentiable (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0) :
    ∃ x : ι → ℝ, Ω ∈ 𝓝 x ∧ DifferentiableAt ℝ B x := by
  let := Fintype.ofFinite ι
  obtain ⟨s, hs, hsΩ⟩ := Metric.mem_nhds_iff.mp hΩ
  let r := s / 5
  have hr : 0 < r := by unfold r; positivity
  have sub : {x | ‖x‖ ≤ 4 * r} ⊆ Ω := by
    apply subset_trans _ hsΩ
    intro x (hx : ‖x‖ ≤ _)
    rw [Metric.mem_ball, dist_zero_right]
    unfold r at hx
    linarith
  have sub' : Metric.ball 0 r ⊆ Ω := by
    apply subset_trans _ sub
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le.trans (by linarith)
  obtain ⟨_, hLip⟩ := lipschitz h hr sub
  let μ : Measure (ι → ℝ) := volume
  have pos := Metric.isOpen_ball.measure_pos μ
    ⟨(0 : ι → ℝ), Metric.mem_ball_self hr⟩
  by_contra hno
  apply pos.ne'
  refine measure_mono_null ?_ (ae_iff.mp <|
    hLip.ae_differentiableWithinAt_of_mem (μ := μ))
  intro x hx he
  have hn := Metric.isOpen_ball.mem_nhds hx
  exact hno ⟨x, mem_of_superset hn sub', (he hx).differentiableAt hn⟩

private lemma deriv_le {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (h0 : f 0 = g 0) (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) :
    f' ≤ g' := by
  apply le_of_tendsto_of_tendsto (hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [hle, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, slope_def_field, h0, sub_zero]
  gcongr

private lemma deriv_cost {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt B D x) (a : ι → ℝ) :
    HasDerivAt (fun t : ℝ => B (x - t • a)) (-D a) 0 := by
  let := Fintype.ofFinite ι
  have ha := ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_sub x
  have hh : HasFDerivAt B D (x - (0 : ℝ) • a) := by simpa using hD
  simpa only [one_smul, map_neg] using! hh.comp_hasDerivAt 0 ha

omit [Finite ι] in
private lemma nearby {x : ι → ℝ} (hx : Ω ∈ 𝓝 x) (a : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), x - t • a ∈ Ω := by
  have hc : ContinuousAt (fun t : ℝ => x - t • a) 0 := by fun_prop
  exact hc.eventually (by simpa using hx)

section

variable {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}

private lemma derivative_mono (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x)
    (hD : HasFDerivAt B D x) : Monotone D := by
  intro a b hab
  apply neg_le_neg_iff.mp
  apply deriv_le (deriv_cost hD b) (deriv_cost hD a) (by simp)
  filter_upwards [(nearby hx b).filter_mono nhdsWithin_le_nhds,
    (nearby hx a).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hb ha (ht : 0 < t)
  exact h.mono hb ha (fun i => sub_le_sub_left
    (mul_le_mul_of_nonneg_left (hab i) ht.le) _)

private lemma cost_le_peak_mul (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x)
    (hD : HasFDerivAt B D x)
    {peak : ℝ} (hp : 0 < peak) :
    B x - C x peak ≤ peak * D 1 := by
  have hx' := mem_of_mem_nhds hx
  have h0 := h.agrees hx' hx' le_rfl (by simp)
  have hd : HasDerivWithinAt (C x) (-D 1) (Ici 0) 0 := by
    apply (deriv_cost hD 1).hasDerivWithinAt.congr_of_eventuallyEq _ (by simpa)
    filter_upwards [(nearby hx 1).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t hy ht using h.agrees hx' hy ht (by simp)
  have hs := (h.convex _ hx').le_slope_of_hasDerivWithinAt self_mem_Ici hp.le hp hd
  rw [slope_def_field, h0, sub_zero, le_div_iff₀ hp] at hs
  linarith

variable {V : Type}

/-- Derivative form of the activation inequality. -/
private lemma derivative_bound
    (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x) (hD : HasFDerivAt B D x)
    {fee U M : ℝ} (hf : 0 ≤ fee)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M) (hm : 0 < M)
    {a : V → ι → ℝ}
    (hPF : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * C x (c / M * fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    D (∑ v ∈ s, w v • a v) ≤ fee * D 1 + U := by
  let b : ι → ℝ := (fee / M) • 1
  have hf₁ := (deriv_cost hD b).const_mul M
  have hf₂ : HasDerivAt (fun t : ℝ => ∑ v ∈ s, w v * B (x - t • a v) + t * U)
      (∑ v ∈ s, w v * (-D (a v)) + 1 * U) 0 := by
    refine HasDerivAt.add ?_ ((hasDerivAt_id' _).mul_const U)
    exact HasDerivAt.fun_sum fun v _ => (deriv_cost hD (a v)).const_mul _
  have hd := deriv_le hf₁ hf₂ (by simp [← Finset.sum_mul, hw]) (by
    filter_upwards [hPF, (nearby hx b).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with c hc hy (hc0 : 0 < c)
    rw [h.agrees (mem_of_mem_nhds hx) hy (by positivity) (by intro; simp [b]; ring)] at hc
    exact hc)
  have he : M * -D b = -(fee * D 1) := by
    dsimp only [b]
    rw [map_smul, smul_eq_mul]
    field_simp
  rw [he] at hd
  simp_rw [mul_neg, Finset.sum_neg_distrib, one_mul] at hd
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  linarith

end

/-- Activation penalty bound via perturbations. `fee` is an archimedean fee compared to the
gain at each facet, `surplus` the gap above it, `peak` a shift big enough to get to base cost.
`U` includes losses due to earlier sensors and a small loss paid on all new sensors. The
place directional comparison `hPF` comes from a product formula for the pressure. -/
theorem penalty_bound {V : Type} {peak fee surplus U b base M : ℝ}
    (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0)
    (hp : 0 < peak) (hz : ∀ x ∈ Ω, C x peak ≤ base)
    (hb : ∀ x ∈ Ω, b ≤ B x)
    (hf : 0 ≤ fee) (hs : 0 ≤ surplus)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M) (hm : 0 < M)
    {a : V → ι → ℝ}
    (hgain : ∀ i, fee + surplus ≤ ∑ v ∈ s, w v * a v i)
    (hPF : ∀ x, Ω ∈ 𝓝 x → ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * C x (c / M * fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    surplus * (b - base) ≤ peak * U := by
  obtain ⟨x, hx, D, hD⟩ := differentiable h hΩ
  have hx' := mem_of_mem_nhds hx
  have c₁ := (sub_le_sub (hb x hx') (hz x hx')).trans (cost_le_peak_mul h hx hD hp)
  have c₂ := derivative_bound h hx hD hf hw hm (hPF x hx)
  have c₃ : D ((fee + surplus) • 1) ≤ _ :=
    (derivative_mono h hx hD (by intro i; simpa [Finset.sum_apply] using hgain i)).trans c₂
  rw [map_smul, smul_eq_mul, add_mul, add_le_add_iff_left] at c₃
  calc
    _ ≤ surplus * (peak * D 1) := by gcongr
    _ = peak * (surplus * D 1) := mul_left_comm ..
    _ ≤ _ := by gcongr

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
