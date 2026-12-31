module

public import OAI.MathematicalPhysics.NewtonianGravity.Disintegration
import Mathlib.Analysis.Calculus.MeanValue

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter MeasureTheory
open scoped Topology ENNReal FastNormed FastProdVol
open Metric Module

section

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A bounded-cost point for estimating fiber volumes. -/
structure FiberControl (f : E → B) (x : E) (K : ℝ) : Prop where
  norm_le : ‖x‖ ≤ K
  c2 : ∀ y ∈ Metric.ball x K⁻¹, ContDiffAt ℝ 2 f y
  bound : ∀ y ∈ Metric.ball x K⁻¹, ‖iteratedFDeriv ℝ 2 f y‖ ≤ K
  right : ∃ L : B →L[ℝ] E, ‖L‖ ≤ K ∧ ∀ z, fderiv ℝ f x (L z) = z

variable {K : ℝ} {x : E} {f : E → B}

theorem FiberControl.regular (h : FiberControl f x K) (hK : 0 < K) : x ∈ regularSet f := by
  obtain ⟨L, -, hL⟩ := h.right
  exact ⟨(h.c2 x (mem_ball_self (inv_pos.mpr hK))).of_le (by decide),
    fun z => ⟨_, hL z⟩⟩

private theorem FiberControl.local_injective (h : FiberControl f x K) (hK : 2 ≤ K) :
    ∃ L : B →L[ℝ] E, (∀ t ∈ ball 0 (K ^ 6)⁻¹, ‖L t‖ ≤ (K ^ 5)⁻¹) ∧
      ∀ p ∈ ball x (3 * (K ^ 5)⁻¹), ∀ q ∈ ball x (3 * (K ^ 5)⁻¹),
        ∀ t, p - q = L t → ‖t‖ ≤ 2 * dist (f p) (f q) := by
  obtain ⟨L, hLn, hL⟩ := h.right
  have hK' := zero_lt_two.trans_le hK
  refine ⟨L, fun t ht => ?_, fun p hp q hq t ht => ?_⟩
  · apply (L.le_of_opNorm_le hLn t).trans
    apply (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp ht).le hK'.le).trans
    apply le_of_eq
    field_simp
  let r := 3 * (K ^ 5)⁻¹
  have hr : ball x r ⊆ ball x K⁻¹ := by
    refine ball_subset_ball ?_
    unfold r
    field_simp
    exact (by norm_num : (3 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ zero_le_two hK 4)
  have hdf : ∀ z ∈ ball x r, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * r := by
    intro z hz
    have hbound : ∀ y ∈ ball x K⁻¹, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K := by
      intro y hy
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact h.bound y hy
    apply ((convex_ball ..).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => ((h.c2 y hy).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
      hbound (mem_ball_self (inv_pos.mpr hK')) (hr hz)).trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hK'.le
  have he := (convex_ball ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (h.c2 y (hr hy)).differentiableAt (by decide)) hdf hq hp
  rw [ht, hL, norm_sub_rev] at he
  have hsmall : K * r * K ≤ 1 / 2 := by
    unfold r
    field_simp
    exact (by norm_num : (3 : ℝ) * 2 ≤ 2 ^ 3).trans (pow_le_pow_left₀ zero_le_two hK 3)
  have : ‖t‖ - ‖f p - f q‖ ≤ 1 / 2 * ‖t‖ := by
    apply (norm_sub_norm_le ..).trans
    apply he.trans
    apply (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le hLn t) (by unfold r; positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  rw [dist_eq_norm]
  linarith only [this]

end

variable (E B C : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasureSpace B]
  [FiniteDimensional ℝ B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [MeasureSpace C]
  [FiniteDimensional ℝ C] [BorelSpace C] [Measure.IsAddHaarMeasure (volume : Measure C)]

section
variable {E B} {a : Set E} {M : ℝ≥0∞} {x : E} {R r ρ : ℝ}

/-- Average translations of `a` by vectors indexed by a small ball of the parameter space. -/
private theorem double_count (ha : MeasurableSet a) (hax : a ⊆ ball x R)
    (L : B →L[ℝ] E) (hL : ∀ t ∈ ball 0 ρ, ‖L t‖ ≤ r)
    (h : ∀ y, volume ({t | y + L t ∈ a} ∩ ball 0 ρ) ≤ M) :
    volume a * volume (ball (0 : B) ρ) ≤ M * volume (ball x (R + r)) := by
  let s : Set (E × B) := {p | p.1 + L p.2 ∈ a}
  have hs : MeasurableSet s :=
    (measurable_fst.add (L.continuous.measurable.comp measurable_snd)) ha
  calc
    _ ≤ ((volume.restrict (ball x (R + r))).prod (volume.restrict (ball 0 ρ))) s := by
      rw [Measure.prod_apply_symm hs, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball (fun t ht => ?_)
      rw [Measure.restrict_apply' measurableSet_ball]
      calc
        volume a = volume ((· + L t) ⁻¹' a) := (measure_preimage_add_right _ _ _).symm
        _ ≤ _ := by
          refine measure_mono fun y hy => ⟨hy, ?_⟩
          have hd : dist y (y + L t) ≤ r := by
            rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
            exact hL t ht
          exact (dist_triangle y (y + L t) x).trans_lt (by
            rw [add_comm R r]
            exact add_lt_add_of_le_of_lt hd (hax hy))
    _ ≤ _ := by
      rw [Measure.prod_apply hs, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball (fun y _ => ?_)
      rw [Measure.restrict_apply' measurableSet_ball]
      exact h y

private theorem average_balls (ha : MeasurableSet a) (hax : a ⊆ ball x R) (hr : 0 < r)
    (h : ∀ y, volume (a ∩ ball y r) ≤ M * volume (ball (0 : E) r)) :
    volume a ≤ M * volume (ball x (R + r)) := by
  apply (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : E) hr).ne'
    measure_ball_lt_top.ne).mp
  rw [mul_right_comm M]
  refine double_count ha hax (.id ℝ E) (fun _ ht => (mem_ball_zero_iff.mp ht).le) (fun y => ?_)
  refine le_trans ?_ (h y)
  rw [← measure_preimage_add volume y (a ∩ ball y r)]
  refine measure_mono fun t ht => ⟨ht.1, ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact mem_ball_zero_iff.mp ht.2

/-- Local double count if translated intersections force a small parameter difference. -/
private theorem local_bound {δ : ℝ} (b : B)
    (ha : MeasurableSet a) (hax : a ⊆ ball x r) (hρ : 0 < ρ)
    (L : B →L[ℝ] E) (hL : ∀ t ∈ ball 0 ρ, ‖L t‖ ≤ r)
    (h : ∀ p ∈ a, ∀ q ∈ a, ∀ t, p - q = L t → ‖t‖ < 4 * δ) :
    volume a ≤
      (ENNReal.ofReal (2 ^ finrank ℝ E) * ENNReal.ofReal (4 ^ finrank ℝ B) /
        volume (ball (0 : B) ρ) * volume (ball b δ)) *
          volume (ball (0 : E) r) := by
  rw [div_eq_mul_inv, mul_right_comm _ _ (volume (ball b δ)), mul_right_comm _ _ (volume _),
    ← div_eq_mul_inv]
  refine (ENNReal.le_div_iff_mul_le (.inl (measure_ball_pos _ _ hρ).ne')
    (.inl measure_ball_lt_top.ne)).mpr ?_
  calc
    _ ≤ volume (ball (0 : B) (4 * δ)) * volume (ball x (r + r)) := by
      refine double_count ha hax L hL fun y => ?_
      rcases ({t | y + L t ∈ a} ∩ ball 0 ρ).eq_empty_or_nonempty with he | ⟨t, ht⟩
      · rw [he, measure_empty]
        exact zero_le
      rw [← volume.addHaar_ball_center t]
      refine measure_mono fun s hs => ?_
      rw [mem_ball, dist_eq_norm]
      exact h _ hs.1 _ ht.1 _ (by rw [map_sub, add_sub_add_left_eq_sub])
    _ = _ := by
      rw [← two_mul, volume.addHaar_ball_mul_of_pos _ zero_lt_two,
        volume.addHaar_ball_mul_of_pos _ (by norm_num : (0 : ℝ) < 4),
        volume.addHaar_ball_center b]
      ac_rfl

end

private theorem polynomial_volume_ratio (A : ℝ≥0∞) (hA : A < ∞) :
    ∃ N : ℕ, ∀ K : ℝ, 2 ≤ K →
      A / volume (ball (0 : B) (K ^ 6)⁻¹) * volume (ball (0 : E) (K ^ 2)) ≤
        ENNReal.ofReal (K ^ N) := by
  let c := A * (volume (ball (0 : B) 1))⁻¹ * volume (ball (0 : E) 1)
  have hv := measure_ball_pos volume (0 : B) one_pos
  have hc : c < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hA (ENNReal.inv_lt_top.mpr hv)) measure_ball_lt_top
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c.toReal one_lt_two
  refine ⟨n + 6 * finrank ℝ B + 2 * finrank ℝ E, fun K hK => ?_⟩
  have hK' := zero_lt_two.trans_le hK
  have hn' : c ≤ ENNReal.ofReal (K ^ n) :=
    (ENNReal.ofReal_toReal hc.ne).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hn.le.trans (pow_le_pow_left₀ zero_le_two hK _)))
  rw [pow_add, ENNReal.ofReal_mul (pow_nonneg hK'.le _),
    pow_add, ENNReal.ofReal_mul (pow_nonneg hK'.le _)]
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' hn' le_rfl) le_rfl)
  apply le_of_eq
  rw [volume.addHaar_ball_of_pos _ (inv_pos.mpr (pow_pos hK' 6)),
    volume.addHaar_ball_of_pos _ (pow_pos hK' 2), div_eq_mul_inv,
    ENNReal.mul_inv (.inr measure_ball_lt_top.ne) (.inr hv.ne'), inv_pow,
    ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
  unfold c
  rw [pow_mul, pow_mul]
  ac_rfl

/-- In fact we can take an open envelope that satisfies the fiber bound
uniformly (which makes integration convenient). -/
theorem exists_fiberVol_le_pow_open :
    ∃ N : ℕ, ∀ K : ℝ, 2 ≤ K → ∀ f : E → B,
      ∃ s : Set E, IsOpen s ∧ {x | FiberControl f x K} ⊆ s ∧ s ⊆ regularSet f ∧
        ∀ b, fiberVol f b s ≤ ENNReal.ofReal (K ^ N) := by
  let A := ENNReal.ofReal (2 ^ finrank ℝ E) * ENNReal.ofReal (4 ^ finrank ℝ B)
  obtain ⟨N, hN⟩ := polynomial_volume_ratio E B A
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine ⟨N, fun K hK f => ?_⟩
  have hK' := zero_lt_two.trans_le hK
  let r := (K ^ 5)⁻¹
  have hr : 0 < r := inv_pos.mpr (pow_pos hK' _)
  let R := K ^ 2 - r
  have hR : K < R := by
    have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hK))
    have := mul_le_mul_of_nonneg_right hK hK'.le
    unfold R
    linarith only [this, hK, hr']
  let s := thickening r {x | FiberControl f x K} ∩ ball 0 R ∩ regularSet f
  have hs : IsOpen s :=
    (isOpen_thickening.inter isOpen_ball).inter (isOpen_regularSet f)
  have hc : {x | FiberControl f x K} ⊆ s := fun _ (hx : FiberControl ..) =>
    ⟨⟨self_subset_thickening hr _ hx, mem_ball_zero_iff.mpr (hx.norm_le.trans_lt hR)⟩,
      hx.regular hK'⟩
  refine ⟨s, hs, hc, inter_subset_right, fun b => fiberVol_le_of_slab hs
    (Eventually.frequently (.of_forall fun δ => ?_))⟩
  let a := s ∩ f ⁻¹' ball b δ
  have hm : MeasurableSet a := by
    have : ContinuousOn f s := fun _ hx => hx.2.1.continuousAt.continuousWithinAt
    exact (measurable_restrict_iff hs.measurableSet).mp this.domRestrict.measurable measurableSet_ball
  have hsub : a ⊆ ball 0 R := fun _ hx => hx.1.1.2
  calc
    volume a ≤ A / volume (ball (0 : B) (K ^ 6)⁻¹) * volume (ball b δ) *
        volume (ball (0 : E) (R + r)) := by
      refine average_balls hm hsub hr (fun y => ?_)
      rcases (a ∩ ball y r).eq_empty_or_nonempty with he | ⟨z, hz⟩
      · rw [he, measure_empty]
        exact zero_le
      obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp hz.1.1.1.1
      obtain ⟨L, hL, hinj⟩ := FiberControl.local_injective hx hK
      refine local_bound b (hm.inter measurableSet_ball) inter_subset_right
        (inv_pos.mpr (pow_pos hK' _)) L hL (fun p hp q hq t ht => ?_)
      have hball : ball y r ⊆ ball x (3 * r) := by
        intro w hw
        have hyz : dist y z < r := dist_comm z y ▸ (mem_ball.mp hz.2)
        rw [mem_ball, show 3 * r = r + (r + r) by ring]
        exact (dist_triangle w y x).trans_lt (add_lt_add (mem_ball.mp hw)
          ((dist_triangle y z x).trans_lt (add_lt_add hyz hzx)))
      apply (hinj p (hball hp.2) q (hball hq.2) t ht).trans_lt
      have hp' : dist (f p) b < δ := hp.1.2
      have hq' : dist (f q) b < δ := hq.1.2
      linarith only [hp', hq', dist_triangle (f p) b (f q), dist_comm b (f q)]
    _ ≤ _ := by
      rw [show R + r = K ^ 2 from sub_add_cancel _ _, mul_right_comm]
      exact mul_le_mul' (hN K hK) le_rfl

theorem exists_fiberVol_le_pow :
    ∃ N : ℕ, ∀ K : ℝ, 2 ≤ K → ∀ (f : E → B) (b : B),
      fiberVol f b {x | FiberControl f x K} ≤ ENNReal.ofReal (K ^ N) := by
  obtain ⟨N, hN⟩ := exists_fiberVol_le_pow_open E B
  refine ⟨N, fun K hK f b => ?_⟩
  obtain ⟨_, _, hs, _, h⟩ := hN K hK f
  exact (measure_mono hs).trans (h b)

private theorem preimage_bound {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} {g : X → Z} {a r u : Set X}
    {w : Z → ℝ≥0∞} {D : ℝ≥0∞}
    (h : ∀ t, MeasurableSet t → ∫⁻ z in t, w z ∂ν = μ (u ∩ g ⁻¹' t ∩ r))
    (ha : a ⊆ u) (hu : u ⊆ r) (hw : ∀ z, w z ≤ D) (s : Set Z) :
    μ (a ∩ g ⁻¹' s) ≤ D * ν s := by
  rw [← measure_toMeasurable s, ← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono hw)
  rw [h _ (measurableSet_toMeasurable ν s)]
  exact measure_mono (fun _ hx => ⟨⟨ha hx.1, subset_toMeasurable ν s hx.2⟩, hu (ha hx.1)⟩)

theorem exists_volume_preimage_le_pow :
    ∃ N : ℕ, ∀ K : ℝ, 2 ≤ K → ∀ (g : E → C) (s : Set C),
      volume ({x | FiberControl g x K} ∩ g ⁻¹' s)
        ≤ ENNReal.ofReal (K ^ N) * volume s := by
  obtain ⟨N, hN⟩ := exists_fiberVol_le_pow_open E C
  refine ⟨N, fun K hK g s => ?_⟩
  obtain ⟨u, hu, ha, hr, hw⟩ := hN K hK g
  exact preimage_bound (fun _ => setLIntegral_fiberVol_apply g hu.measurableSet) ha hr hw s

theorem exists_fiberVol_preimage_le_pow :
    ∃ N : ℕ, ∀ K : ℝ, 2 ≤ K → ∀ (f : E → B) (g : E → C) (b : B) (s : Set C),
      fiberVol f b ({x | FiberControl (fun y ↦ (f y, g y)) x K} ∩ g ⁻¹' s)
        ≤ ENNReal.ofReal (K ^ N) * volume s := by
  obtain ⟨N, hN⟩ := exists_fiberVol_le_pow_open E (B × C)
  refine ⟨N, fun K hK f g b s => ?_⟩
  obtain ⟨u, hu, ha, hr, hw⟩ := hN K hK (fun y => (f y, g y))
  exact preimage_bound (fun _ => setLIntegral_fiberVol_prod_apply f g b hu.measurableSet)
    ha hr (fun z => hw (b, z)) s

end OAI.MathematicalPhysics.NewtonianGravity
