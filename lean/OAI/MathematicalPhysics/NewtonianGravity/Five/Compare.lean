module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Lens

/-!
# Comparing packet laws

We use the §2 isometry and Fourier covariance, and replace Weyl estimates by
a locality argument. Assume the normalized windows concentrate at zero, in
both representations, at the chosen scales (`Suitable`). Then the transform T

* almost intertwines position (resp. momentum) readings with phase readings of the
  first (resp. second) coordinate;
* almost intertwines joint readings between different windows, in the sense
  that the multiplier commutes up to small error with T₁ T₂† (`Suitable.pair`).

Here readings can use bounded uniformly continuous functions of scaled coordinates,
and errors are small even in operator norm. Thus we get expectation comparisons on
arbitrary varying states. In particular (`Compare`), sharp position and momentum
have the same weak limits as the Husimi marginals, and lens packet laws (for transport)
have the same weak limits as Husimi laws, also in the long-time scaling.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace Real BoundedContinuousFunction

namespace OAI.MathematicalPhysics.NewtonianGravity.Five
open scoped FastWave OAI.MathematicalPhysics.NewtonianGravity.FastNormed
namespace Packet

namespace Local

open Metric

variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]

local notation:25 X " ⇒ " Y:25 => Wave X →L[ℂ] Wave Y

theorem comp_bound {T : Y ⇒ Z} {R : X ⇒ Y} {c d : ℝ}
    (hT : ‖T‖ ≤ c) (hR : ‖R‖ ≤ d) : ‖T ∘L R‖ ≤ c * d :=
  (T.opNorm_comp_le R).trans (mul_le_mul hT hR (norm_nonneg _) ((norm_nonneg _).trans hT))

/-! ### Finite propagation via kernels -/

variable {δ ε : ℝ} {T R : X ⇒ Y}

section

variable {E : Type} [MetricSpace E] {p : X → E} {q : Y → E} {s : Z → E}

def Short (δ : ℝ) (p : X → E) (q : Y → E) (T : X ⇒ Y) : Prop :=
  ∃ k : Y → Wave X,
    (∀ u, T u =ᵐ[volume] (fun y => ⟪k y, u⟫_ℂ)) ∧
    ∀ y, ∀ᵐ x ∂volume, k y x ≠ 0 → dist (p x) (q y) ≤ δ

structure Fine (δ : ℝ) (p : X → E) (q : Y → E) (T : X ⇒ Y) : Prop where
  norm : ‖T‖ ≤ 1
  approx : ∃ R, ‖T - R‖ ≤ δ ∧ ‖R‖ ≤ 1 ∧ Short δ p q R

variable {V : X ⇒ Z}

theorem Short.pair (hT : Short δ p q T) (hV : Short δ p s V) :
    Short (δ + δ) s q (T ∘L dag V) := by
  obtain ⟨k, hk, hkp⟩ := hT
  obtain ⟨l, hl, hlp⟩ := hV
  refine ⟨fun y => V (k y), fun u =>
    (hk _).trans (.of_forall fun y => V.adjoint_inner_right (k y) u), fun y => ?_⟩
  filter_upwards [hl (k y)] with z hz
  intro hne
  by_contra hfar
  apply hne
  rw [hz, Wave.inner_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hlp z, hkp y] with x hl hk
  by_cases h : l z x = 0
  · rw [h, map_zero, zero_mul, Pi.zero_apply]
  · have hk' : k y x = 0 := by
      by_contra h'
      exact hfar ((dist_triangle_left ..).trans (add_le_add (hl h) (hk h')))
    rw [hk', mul_zero, Pi.zero_apply]

open ContinuousLinearMap in
theorem Fine.pair (hT : Fine δ p q T) (hV : Fine δ p s V) :
    Fine (δ + δ) s q (T ∘L dag V) := by
  obtain ⟨R, hr, hr1, hR⟩ := hT.approx
  obtain ⟨U, hu, hu1, hU⟩ := hV.approx
  have hv := (norm_dag V).trans_le hV.norm
  have hue := (norm_dag U).trans_le hu1
  have hdiff : ‖dag V - dag U‖ ≤ δ := by
    rw [dag, dag, ← map_sub]
    exact (norm_dag _).trans_le hu
  refine ⟨(comp_bound hT.norm hv).trans (one_mul _).le,
    _, ?_, (comp_bound hr1 hue).trans (one_mul _).le, hR.pair hU⟩
  have ha := norm_add_le_of_le (comp_bound hr hv)
    (comp_bound hr1 hdiff)
  rwa [sub_comp, comp_sub, sub_add_sub_cancel, mul_one, one_mul] at ha

def Agree (s : Set X) (u v : Wave X) : Prop :=
  ∀ᵐ x ∂volume, x ∈ s → u x = v x

theorem Agree.sub {s : Set X} {u v u' v' : Wave X} (h : Agree s u u') (h' : Agree s v v') :
    Agree s (u - v) (u' - v') := by
  filter_upwards [Lp.coeFn_sub u v, Lp.coeFn_sub u' v', h, h'] with x h₁ h₂ hu hv
  intro hx
  rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, hu hx, hv hx]

/-- Two inputs agreeing locally give outputs agreeing on a smaller ball. -/
theorem Short.agree (hT : Short δ p q T) (a : E) {u v : Wave X}
    (h : Agree (p ⁻¹' closedBall a (2 * δ)) u v) :
    Agree (q ⁻¹' closedBall a δ) (T u) (T v) := by
  obtain ⟨k, hk, hkp⟩ := hT
  filter_upwards [hk u, hk v] with y hu hv
  intro hy
  rw [hu, hv, Wave.inner_eq, Wave.inner_eq]
  apply integral_congr_ae
  filter_upwards [hkp y, h] with x hk hx
  by_cases hz : k y x = 0
  · rw [hz, map_zero, zero_mul, zero_mul]
  · rw [two_mul] at hx
    rw [hx ((dist_triangle ..).trans (add_le_add (hk hz) hy))]

end

/-! ### Local-to-global bound -/

theorem agree_onSet {s : Set X} (hs : MeasurableSet s) (u : Wave X) :
    Agree s u (onSet s u) := by
  filter_upwards [onSet_ae hs u] with x he
  intro hx
  rw [he, Set.indicator_of_mem hx]

theorem Agree.onSet_le {s : Set X} {u v : Wave X} (h : Agree s u v) (hs : MeasurableSet s) :
    ‖onSet s u‖ ≤ ‖v‖ := by
  have he : onSet s u = onSet s v := Lp.ext <| by
    filter_upwards [onSet_ae hs u, onSet_ae hs v, h] with x hu hv huv
    rw [hu, hv]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, huv hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  rw [he]
  exact norm_onSet_le s v

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : X → E} {q : Y → E}

theorem average (hp : Measurable p) (u : Wave X) (r : ℝ) :
    (∫⁻ a, ENNReal.ofReal (‖onSet (p ⁻¹' closedBall a r) u‖ ^ 2)) =
    volume (closedBall (0 : E) r) * ENNReal.ofReal (‖u‖ ^ 2) := by
  let s := {z : E × X | dist (p z.2) z.1 ≤ r}
  have hs : MeasurableSet s :=
    measurableSet_le ((hp.comp measurable_snd).dist measurable_fst) measurable_const
  calc
    _ = (volume.prod (sqLaw u)) s := by
      rw [Measure.prod_apply hs]
      refine lintegral_congr fun a => ?_
      rw [norm_onSet_sq (hp measurableSet_closedBall), ofReal_measureReal]
      rfl
    _ = ∫⁻ _x : X, volume (closedBall (0 : E) r) ∂sqLaw u := by
      rw [Measure.prod_apply_symm hs]
      refine lintegral_congr fun x => ?_
      have he : (fun a => (a, x)) ⁻¹' s = closedBall (p x) r :=
        Set.ext fun a => by change dist (p x) a ≤ r ↔ dist a (p x) ≤ r; rw [dist_comm]
      rw [he, Measure.addHaar_closedBall_center]
    _ = _ := by rw [lintegral_const, sqLaw_univ]

variable (E) in
def factor : ℝ := √(2 ^ Module.finrank ℝ E)

theorem global_le (hp : Measurable p) (hq : Measurable q) (hδ : 0 < δ) (hε : 0 ≤ ε)
    {u : Wave X} {v : Wave Y}
    (h : ∀ a, ‖onSet (q ⁻¹' closedBall a δ) v‖ ≤ ε * ‖onSet (p ⁻¹' closedBall a (2 * δ)) u‖) :
    ‖v‖ ≤ ε * factor E * ‖u‖ := by
  have hvol := measure_closedBall_pos volume (0 : E) hδ
  have hn := pow_nonneg (zero_le_two (α := ℝ)) (Module.finrank ℝ E)
  rw [factor, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
    ← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
    ← ENNReal.mul_le_mul_iff_right hvol.ne' measure_closedBall_lt_top.ne,
    ← average hq, mul_pow, mul_pow, Real.sq_sqrt hn,
    mul_assoc (ε ^ 2), ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul hn,
    mul_left_comm _ (ENNReal.ofReal (ε ^ 2)), mul_left_comm (volume _),
    ← mul_assoc _ (volume _), ← Measure.addHaar_closedBall_mul volume 0 zero_le_two hδ.le,
    ← average hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun a => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h a) 2)

/-! ### Intertwining defect -/

section

variable {K : Type} [TopologicalSpace K] (f : K →ᵇ ℂ)

def pull (i : X → K) : X ⇒ X :=
  mult (fun x => f (i x))

def dev (i : X → K) (j : Y → K) (T : X ⇒ Y) : X ⇒ Y :=
  pull f j ∘L T - T ∘L pull f i

theorem bound (i : X → K) : ∀ᵐ x ∂volume, ‖f (i x)‖ ≤ ‖f‖ :=
  .of_forall fun _ => f.norm_coe_le_norm _

theorem pull_norm (i : X → K) : ‖pull f i‖ ≤ ‖f‖ :=
  norm_mult_le (norm_nonneg _) (bound f i)

/-- Stability under a change of operator. -/
theorem shift (i : X → K) (j : Y → K) (h : ‖T - R‖ ≤ δ) :
    ‖dev f i j T‖ ≤ ‖dev f i j R‖ + δ * (‖f‖ + ‖f‖) := by
  have hd : ‖dev f i j (T - R)‖ ≤ ‖f‖ * δ + δ * ‖f‖ :=
    norm_sub_le_of_le (comp_bound (pull_norm f j) h) (comp_bound h (pull_norm f i))
  have he : dev f i j T - dev f i j R = dev f i j (T - R) := by
    rw [dev, dev, dev, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      sub_sub_sub_comm]
  rw [mul_comm _ δ, ← mul_add, ← he] at hd
  have hh := norm_add_le_of_le (le_refl ‖dev f i j R‖) hd
  rwa [add_sub_cancel] at hh

variable [MeasurableSpace K] [BorelSpace K] {i i' : X → K} {j j' : Y → K}

theorem mem (hi : Measurable i) : MemLp (fun x => f (i x)) ∞ :=
  memLp_top_of_bound
    (f.continuous.measurable.comp hi).aestronglyMeasurable
    ‖f‖ (bound f i)

theorem Agree.pull_on {s : Set X} {u v : Wave X} (h : Agree s u v)
    (hi : Measurable i) (hi' : Measurable i') (he : Set.EqOn i i' s) :
    Agree s (pull f i u) (pull f i' v) := by
  unfold pull
  filter_upwards [h, mult_ae (mem f hi) u, mult_ae (mem f hi') v] with x h hu hv
  intro hx
  rw [hu, hv, h hx, he hx]

theorem pull_small (hi : Measurable i) (c : ℂ) (hs : ∀ x, dist (f (i x)) c ≤ ε)
    (u : Wave X) : ‖pull f i u - c • u‖ ≤ ε * ‖u‖ := by
  have hc := memLp_top_const (μ := (volume : Measure X)) c
  rw [pull, ← mult_const, ← mult_sub (mem f hi) hc]
  refine norm_mult_apply_le ((mem f hi).sub hc) (.of_forall fun x => ?_) u
  rw [Pi.sub_apply, ← dist_eq_norm]
  exact hs x

/-- Small defect if both symbols are close to the same constant. -/
theorem small (hi : Measurable i) (hj : Measurable j) (hT : ‖T‖ ≤ 1) (hε : 0 < ε)
    (c : ℂ) (hi' : ∀ x, dist (f (i x)) c ≤ ε / 2) (hj' : ∀ y, dist (f (j y)) c ≤ ε / 2) :
    ‖dev f i j T‖ ≤ ε := by
  have hn (u) : ‖T u‖ ≤ ‖u‖ := (T.le_of_opNorm_le hT u).trans (one_mul _).le
  refine (dev f i j T).opNorm_le_bound hε.le fun u => ?_
  have hy := (pull_small f hj c hj' (T u)).trans
    (mul_le_mul_of_nonneg_left (hn u) (half_pos hε).le)
  have h := norm_sub_le_of_le hy ((hn _).trans (pull_small f hi c hi' u))
  rw [map_sub, map_smul, sub_sub_sub_cancel_right, ← add_mul, add_halves] at h
  exact h

variable (X Y E) in
/-- Localize the estimate to balls for a coordinate with fine propagation.

The symbol is `f` pulled back by readings `i` and `j`. At each center we can estimate
instead with any two other readings which agree on the relevant balls. -/
theorem localize (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ {p : X → E} {q : Y → E} {T : X ⇒ Y} {i : X → K} {j : Y → K} {δ : ℝ},
      Measurable p → Measurable q → Measurable i → Measurable j →
      0 < δ → δ ≤ η → Fine δ p q T →
      (∀ a : E, ∃ i' j', Measurable i' ∧ Measurable j' ∧
        Set.EqOn i i' (p ⁻¹' closedBall a (2 * δ)) ∧
        Set.EqOn j j' (q ⁻¹' closedBall a δ) ∧
        ‖dev f i' j' T‖ ≤ η) →
      ‖dev f i j T‖ ≤ ε := by
  let C := ‖f‖ + ‖f‖
  obtain ⟨η, hη, hη'⟩ := exists_pos_mul_lt hε ((1 + C) * factor E + C)
  refine ⟨η, hη, ?_⟩
  intro p q T i j δ hp hq hi hj hδ hδη hfine hloc
  obtain ⟨R, hnear, -, hR⟩ := hfine.approx
  have hnear' := hnear.trans hδη
  have hcost : (η + η * C) * factor E + η * C ≤ ε := by
    rw [mul_comm _ η, mul_add, ← mul_assoc, mul_add, mul_one] at hη'
    exact hη'.le
  have hnn : 0 ≤ η + η * C := add_nonneg hη.le (mul_nonneg hη.le
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  -- It suffices to treat R, with exact finite propagation.
  refine (shift f i j hnear').trans ((add_le_add_left ?_ _).trans hcost)
  refine (dev f i j R).opNorm_le_bound (mul_nonneg hnn (Real.sqrt_nonneg _)) fun u => ?_
  refine global_le hp hq hδ hnn fun a => ?_
  obtain ⟨i', j', hi', hj', hi_eq, hj_eq, hsmall⟩ := hloc a
  -- On the ball we can replace i and j, and restrict u.
  let v := onSet (p ⁻¹' closedBall a (2 * δ)) u
  have honSet : Agree _ u v := agree_onSet (hp measurableSet_closedBall) u
  have hag : Agree (q ⁻¹' closedBall a δ) (dev f i j R u) (dev f i' j' R v) :=
    ((hR.agree a honSet).pull_on f hj hj' hj_eq).sub
      (hR.agree a (honSet.pull_on f hi hi' hi_eq))
  refine (hag.onSet_le (hq measurableSet_closedBall)).trans ((dev f i' j' R).le_of_opNorm_le ?_ v)
  exact (shift f i' j' ((norm_sub_rev R T).le.trans hnear')).trans (add_le_add_left hsmall _)

end

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem clip (hp : Measurable p) (a : E) (hδ : 0 < δ) :
    ∃ p' : X → E, Measurable p' ∧ Set.EqOn p p' (p ⁻¹' closedBall a δ) ∧
      ∀ x, dist (p' x) a ≤ δ := by
  classical
  refine ⟨fun x => if p x ∈ closedBall a δ then p x else a,
    .ite (hp measurableSet_closedBall) hp measurable_const,
    fun x hx => (ite_eq_left hx).symm, fun x => ?_⟩
  dsimp only
  by_cases hx : p x ∈ closedBall a δ
  · rw [ite_eq_left hx]; exact hx
  · rw [ite_eq_right hx, dist_self]; exact hδ.le

variable (X Y) in
/-- Fine propagation in two coordinates gives near-intertwining for joint readings. -/
theorem joint (f : E × E →ᵇ ℂ) (hf : UniformContinuous f) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {p s : X → E} {q t : Y → E} {T : X ⇒ Y},
      Measurable p → Measurable q → Measurable s → Measurable t →
      Fine δ p q T → Fine δ s t T →
      ‖dev f (fun x => (p x, s x)) (fun y => (q y, t y)) T‖ ≤ ε := by
  obtain ⟨η, hη, fst⟩ := localize X Y E f hε
  obtain ⟨θ, hθ, snd⟩ := localize X Y E f hη
  obtain ⟨r, hr, hr'⟩ := uniformContinuous_iff_le.mp hf _ (half_pos hθ)
  let δ := min η (min θ (r / 2))
  have hδ : 0 < δ := lt_min hη (lt_min hθ (half_pos hr))
  have hδθ := (min_le_right η (min θ (r / 2))).trans (min_le_left ..)
  have hδr : δ ≤ r / 2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ, hδ, fun hp hq hs ht hf₁ hf₂ => ?_⟩
  refine fst hp hq (hp.prodMk hs) (hq.prodMk ht) hδ (min_le_left ..) hf₁ fun a => ?_
  obtain ⟨p', hp', e₁, b₁⟩ := clip hp a (mul_pos zero_lt_two hδ)
  obtain ⟨q', hq', e₂, b₂⟩ := clip hq a hδ
  refine ⟨_, _, hp'.prodMk hs, hq'.prodMk ht, fun _ h => Prod.ext (e₁ h) rfl,
    fun _ h => Prod.ext (e₂ h) rfl, ?_⟩
  refine snd hs ht (hp'.prodMk hs) (hq'.prodMk ht) hδ hδθ hf₂ fun b => ?_
  obtain ⟨s', hs', e₃, b₃⟩ := clip hs b (mul_pos zero_lt_two hδ)
  obtain ⟨t', ht', e₄, b₄⟩ := clip ht b hδ
  refine ⟨_, _, hp'.prodMk hs', hq'.prodMk ht', fun _ h => Prod.ext rfl (e₃ h),
    fun _ h => Prod.ext rfl (e₄ h), ?_⟩
  refine small f (hp'.prodMk hs') (hq'.prodMk ht') hf₁.norm hθ (f (a, b))
    (fun x => hr' ?_) (fun y => hr' ?_)
  · rw [Prod.dist_eq]
    exact (max_le (b₁ x) (b₃ x)).trans ((le_div_iff₀' zero_lt_two).mp hδr)
  · rw [Prod.dist_eq]
    exact (max_le (b₂ y) (b₄ y)).trans (hδr.trans (half_lt_self hr).le)

variable {ι : Type*} {l : Filter ι}

theorem single {p : ι → X → E} {q : ι → Y → E} {T : ι → X ⇒ Y}
    (f : E →ᵇ ℂ) (hf : UniformContinuous f)
    (hp : ∀ i, Measurable (p i)) (hq : ∀ i, Measurable (q i))
    (ht : ∀ δ, 0 < δ → ∀ᶠ i in l, Fine δ (p i) (q i) (T i)) :
    Tendsto (fun i => dev f (p i) (q i) (T i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := joint X Y (f.compContinuous .fst) (hf.comp uniformContinuous_fst)
    (half_pos hε)
  filter_upwards [ht δ hδ] with i hi
  rw [dist_zero_right]
  exact (h (hp i) (hq i) (hp i) (hq i) hi hi).trans_lt (half_lt_self hε)

/-! ### Consequence for limit expectations -/

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] (f : K →ᵇ ℝ)

omit [MeasurableSpace K] [BorelSpace K] in
def complexify : K →ᵇ ℂ :=
  BoundedContinuousFunction.comp _ Complex.isometry_ofReal.lipschitzWith f

open LP

theorem expect {p : X → K} (hp : Measurable p) (ψ : State X) :
    ((∫ x, f (p x) ∂ψ.law : ℝ) : ℂ) =
      ⟪ψ.purify, lift (pull (complexify f) p) ψ.purify⟫_ℂ := by
  rw [← integral_complex_ofReal]
  exact ψ.integral_eq_inner ((complexify f).continuous.measurable.comp hp)
    (fun x => (complexify f).norm_coe_le_norm (p x))

theorem expect_dist {p : X → K} {q : Y → K} (hp : Measurable p) (hq : Measurable q)
    (ψ : State X) (φ : State Y)
    (h : ∀ n, T (ψ.vec n) = φ.vec n ∧ dag T (φ.vec n) = ψ.vec n) :
    dist (∫ y, f (q y) ∂φ.law) (∫ x, f (p x) ∂ψ.law) ≤ ‖dev (complexify f) p q T‖ := by
  have hu : lift T ψ.purify = φ.purify := LP.ext fun n => (h n).1
  have hv : (lift T).adjoint φ.purify = ψ.purify := by
    rw [← lift_adjoint]; exact LP.ext fun n => (h n).2
  have hi (u) : ⟪ψ.purify, u⟫_ℂ = ⟪φ.purify, lift T u⟫_ℂ := by
    rw [← hv, ContinuousLinearMap.adjoint_inner_left]
  rw [← Complex.isometry_ofReal.dist_eq, expect f hq, expect f hp, hi, dist_eq_norm,
    ← inner_sub_right]
  refine (norm_inner_le_norm ..).trans ?_
  rw [φ.norm_purify, one_mul, ← hu]
  exact (norm_lift_apply_le (dev _ p q T) _).trans_eq (by rw [ψ.norm_purify, mul_one])

/-- Transfer of expectation limits along asymptotically intertwining operators. -/
theorem transfer {p : ι → X → K} {q : ι → Y → K} {T : ι → X ⇒ Y}
    (ψ : ι → State X) (φ : ι → State Y)
    (hp : ∀ i, Measurable (p i)) (hq : ∀ i, Measurable (q i))
    (h : Tendsto (fun i => dev (complexify f) (p i) (q i) (T i)) l (𝓝 0))
    (ht : ∀ i n, T i ((ψ i).vec n) = (φ i).vec n ∧ dag (T i) ((φ i).vec n) = (ψ i).vec n)
    {a : ℝ} :
    Tendsto (fun i => ∫ y, f (q i y) ∂(φ i).law) l (𝓝 a) ↔
    Tendsto (fun i => ∫ x, f (p i x) ∂(ψ i).law) l (𝓝 a) :=
  tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun i => expect_dist f (hp i) (hq i) _ _ (ht i))
    (tendsto_zero_iff_norm_tendsto_zero.mp h))

theorem tendsto_precomp {T : ι → X ⇒ Z} {R : ι → Y ⇒ Z} (h : Tendsto T l (𝓝 0))
    (hf : ∀ i u, ∃ v, ‖v‖ = ‖u‖ ∧ R i u = T i v) :
    Tendsto R l (𝓝 0) := by
  refine squeeze_zero_norm (fun i => (R i).opNorm_le_bound (norm_nonneg (T i)) fun u => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp h)
  obtain ⟨v, hv, he⟩ := hf i u
  rw [he, ← hv]
  exact (T i).le_opNorm v

end Local

open Local

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {h S P δ ε : ℝ} {w : Wave E}

variable {ι : Type*}

/-! ## Isometries and changes of representation -/

section

variable {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
  [InnerProductSpace ℂ A] [InnerProductSpace ℂ B]
  (U : A ≃ₗᵢ[ℂ] A) (T V : A →L[ℂ] B)

def fromBasis : A →L[ℂ] B :=
  T ∘L U.symm.toLinearIsometry.toContinuousLinearMap

theorem fromBasis_apply (x : A) : fromBasis U T x = T (U.symm x) := rfl

theorem fromBasis_U (x : A) : fromBasis U T (U x) = T x := by
  rw [fromBasis_apply, U.symm_apply_apply]

variable [CompleteSpace A] [CompleteSpace B]

theorem fromBasis_dag (y : B) : dag (fromBasis U T) y = U (dag T y) :=
  ext_inner_right ℂ fun x =>
    ((fromBasis U T).adjoint_inner_left x y).trans
      ((U.inner_map_eq_flip (dag T y) x).trans (T.adjoint_inner_left _ y)).symm

theorem fromBasis_pair :
    fromBasis U T ∘L dag (fromBasis U V) = T ∘L dag V :=
  ContinuousLinearMap.ext fun y =>
    (congrArg (fromBasis U T) (fromBasis_dag U V y)).trans (fromBasis_U U T _)

open ContinuousLinearMap in
theorem dag_pair : dag (T ∘L dag V) = V ∘L dag T :=
  (adjoint_comp T _).trans (congrArg (fun W : A →L[ℂ] B => W ∘L dag T) (adjoint_adjoint V))

end

theorem cancel (h : ℝ) (hw : ‖w‖ = 1) (u : Wave E) :
    dag (transform h w) (transform h w u) = u :=
  DFunLike.congr_fun (isometry h w hw).adjoint_comp_self u

/-! ## Fine propagation of the packet transform -/

variable (U : Wave E ≃ₗᵢ[ℂ] Wave E)

/-- Truncate a window in a chosen representation. -/
theorem truncate (w : Wave E) (r : ℝ) :
    ∃ v, ‖w - v‖ = ‖tail (U w) r‖ ∧ ‖v‖ ≤ ‖w‖ ∧
      ∀ᵐ y ∂volume, U v y ≠ 0 → ‖y‖ ≤ r := by
  let s := {x : E | r < ‖x‖}
  have hs : MeasurableSet s := tailSet_meas r
  refine ⟨U.symm (onSet sᶜ (U w)), ?_, ?_, ?_⟩
  · rw [← U.norm_map (w - _), map_sub, U.apply_symm_apply]
    rw [onSet_compl hs, sub_sub_cancel]
    rfl
  · rw [U.symm.norm_map]
    exact (norm_onSet_le _ (U w)).trans (U.norm_map _).le
  · rw [U.apply_symm_apply]
    filter_upwards [onSet_ae hs.compl (U w)] with y hc
    intro hne
    refine le_of_not_gt fun hy => hne ?_
    change y ∈ s at hy
    exact hc.trans (Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy) _)

theorem basis_norm (h : ℝ) (w : Wave E) :
    ‖fromBasis U (transform h w)‖ ≤ ‖w‖ := by
  refine (fromBasis U (transform h w)).opNorm_le_bound (norm_nonneg _) fun x => ?_
  rw [fromBasis_apply, norm_transform, U.symm.norm_map]

theorem basis_near (hh : 0 < h) (w v : Wave E) :
    ‖fromBasis U (transform h w) - fromBasis U (transform h v)‖ ≤ ‖w - v‖ := by
  have he : fromBasis U (transform h w) - fromBasis U (transform h v) =
      fromBasis U (transform h (w - v)) :=
    ContinuousLinearMap.ext fun x => (transform_window_sub hh w v (U.symm x)).symm
  rw [he]
  exact basis_norm ..

def coord (S : ℝ) (x : E) := S⁻¹ • x

omit [FiniteDimensional ℝ E] in
theorem meas (S : ℝ) : Measurable (coord S : E → E) :=
  measurable_const_smul _

theorem fine (hh : 0 < h) (hS : 0 < S) (hw : ‖w‖ = 1)
    (ht : ‖tail (U w) (δ * S)‖ ≤ δ) (a : E × E → E)
    (hc : ∀ v z, ∃ (c : ℂ) (p : E), U (packet h v z) = c • packet h (U v) (a z, p)) :
    Fine δ (coord S) (coord S ∘ a) (fromBasis U (transform h w)) := by
  obtain ⟨v, hnear, hv, hs⟩ := truncate U w (δ * S)
  refine ⟨(basis_norm ..).trans hw.le, _, (basis_near U hh w v).trans (hnear.le.trans ht),
    (basis_norm ..).trans (hv.trans hw.le), ?_⟩
  refine ⟨fun z => (fourierScale E h : ℂ) • U (packet h v z), ?_, ?_⟩
  · intro u
    refine (transform_ae hh v (U.symm u)).trans ?_
    filter_upwards with z
    rw [amp, inner_smul_left, Complex.conj_ofReal, U.inner_map_eq_flip]
  intro z
  obtain ⟨c, p, he⟩ := hc v z
  dsimp only [Function.comp_apply]
  rw [he, ← mul_smul]
  filter_upwards [(measurePreserving_sub_right volume (a z)).quasiMeasurePreserving.ae hs,
    packet_ae h (U v) (a z) p,
    Lp.coeFn_smul ((fourierScale E h : ℂ) * c) (packet h (U v) (a z, p))]
    with y hs hp he
  intro hne
  rw [coord, coord, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hS.le),
    inv_mul_le_iff₀ hS, dist_eq_norm, mul_comm]
  refine hs fun h0 => hne ?_
  rw [he, Pi.smul_apply, hp, h0, mul_zero, smul_zero]

theorem fine_pos (hh : 0 < h) (hS : 0 < S) (hw : ‖w‖ = 1) (ht : ‖tail w (δ * S)‖ ≤ δ) :
    Fine δ (coord S) (coord S ∘ Prod.fst) (transform h w) :=
  fine (.refl ..) hh hS hw ht Prod.fst fun _ z => ⟨1, z.2, (one_smul ℂ _).symm⟩

theorem fine_mom (hh : 0 < h) (hP : 0 < P) (hw : ‖w‖ = 1)
    (ht : ‖tail (fourierH h w) (δ * P)‖ ≤ δ) :
    Fine δ (coord P) (coord P ∘ Prod.snd) (fromBasis (fourierH h) (transform h w)) :=
  fine _ hh hP hw ht Prod.snd fun v z => ⟨_, _, fourierH_packet hh v z.1 z.2⟩

/-! ## Marginal comparisons -/

/-- Inclusion into compactified space, with spatial scaling. -/
@[expose] public def spot (S : ℝ) (x : E) : OnePoint E := OnePoint.some (S⁻¹ • x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
public theorem continuous_spot (S : ℝ) : Continuous (spot S : E → _) :=
  OnePoint.continuous_coe.comp (continuous_const.smul continuous_id)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
public theorem spot_one : spot 1 = (OnePoint.some : E → _) := by
  funext x
  rw [spot, inv_one, one_smul]

namespace Suitable

variable {l : Filter ι} {h S P : ι → ℝ} {w : ι → Wave E}

open BoundedContinuousFunction (mkOfCompact)

def test (f : C(OnePoint E, ℝ)) : E →ᵇ ℂ :=
  (complexify (mkOfCompact f)).compContinuous ⟨_, OnePoint.continuous_coe⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem test_uc (f : C(OnePoint E, ℝ)) : UniformContinuous (test f) :=
  (CompactSpace.uniformContinuous_of_continuous (complexify (mkOfCompact f)).continuous).comp
    K.uniformContinuous_coe

-- Use `(: _)` to avoid expensive expected-type propagation in these applications.
/-- Asymptotic intertwining of position readings. -/
public theorem pos (hw : Suitable l h S P w) (f : C(OnePoint E, ℝ)) :
    Tendsto (fun i =>
      mult (fun z : E × E => ↑(f (spot (S i) z.1))) ∘L transform (h i) (w i) -
        transform (h i) (w i) ∘L mult (fun x => ↑(f (spot (S i) x)))) l (𝓝 0) := by
  refine (single (T := fun i => transform (h i) (w i)) _ (test_uc f)
    (fun i => meas (S i)) (fun i => (meas (S i)).comp measurable_fst) fun δ hδ => ?_ : _)
  filter_upwards [hw.hh, hw.good δ hδ] with i hi hg
  exact fine_pos hi.1 hi.2.1 hg.norm hg.pos

theorem mom_basis (hw : Suitable l h S P w) (f : C(OnePoint E, ℝ)) :
    Tendsto (fun i => dev (complexify (mkOfCompact f)) (spot (P i)) (spot (P i) ∘ Prod.snd)
      (fromBasis (fourierH (h i)) (transform (h i) (w i)))) l (𝓝 0) := by
  refine (single (T := fun i => fromBasis (fourierH (h i)) (transform (h i) (w i))) _ (test_uc f)
    (fun i => meas (P i)) (fun i => (meas (P i)).comp measurable_snd) fun δ hδ => ?_ : _)
  filter_upwards [hw.hh, hw.good δ hδ] with i hi hg
  exact fine_mom hi.1 hi.2.2 hg.norm hg.mom

/-- Asymptotic intertwining of momentum readings. -/
public theorem mom (hw : Suitable l h S P w) (f : C(OnePoint E, ℝ)) :
    Tendsto (fun i =>
      mult (fun z : E × E => ↑(f (spot (P i) z.2))) ∘L transform (h i) (w i) -
        transform (h i) (w i) ∘L
          (fourierH (h i)).symm.toLinearIsometry.toContinuousLinearMap ∘L
          mult (fun x => ↑(f (spot (P i) x))) ∘L
          (fourierH (h i)).toLinearIsometry.toContinuousLinearMap) l (𝓝 0) := by
  refine tendsto_precomp (hw.mom_basis f) fun i u => ⟨fourierH (h i) u, (fourierH _).norm_map _, ?_⟩
  symm
  rw [dev, sub_apply, ContinuousLinearMap.comp_apply, fromBasis_U]
  rfl

section

variable (hw : Suitable l h S P (fun i => (gaussian (h i) : Wave E)))
  (ψ : ι → State E) (f : C(OnePoint E, ℝ)) {a : ℝ}
include hw

public theorem compare_pos :
    Tendsto (fun i => ∫ z : E × E, f (spot (S i) z.1) ∂husimi (h i) (ψ i)) l (𝓝 a) ↔
    Tendsto (fun i => ∫ x, f (spot (S i) x) ∂posLaw (ψ i)) l (𝓝 a) :=
  (transfer (mkOfCompact f) (T := fun i => transform (h i) (gaussian _))
    ψ (fun i => (ψ i).map (isometry (h i) _ (norm_gaussian _)))
    (fun i => (continuous_spot (S i)).measurable)
    (fun i => (continuous_spot (S i)).measurable.comp measurable_fst)
    (hw.pos f)
    (fun _ _ => ⟨rfl, cancel _ (norm_gaussian _) _⟩) : _)

public theorem compare_mom :
    Tendsto (fun i => ∫ z : E × E, f (spot (P i) z.2) ∂husimi (h i) (ψ i)) l (𝓝 a) ↔
    Tendsto (fun i => ∫ p, f (spot (P i) p) ∂momLaw (h i) (ψ i)) l (𝓝 a) := by
  refine (transfer (mkOfCompact f) (fun i => (ψ i).map (fourierH (h i)).toLinearIsometry)
    (fun i => (ψ i).map (isometry (h i) _ (norm_gaussian _)))
    (fun i => (continuous_spot (P i)).measurable)
    (fun i => (continuous_spot (P i)).measurable.comp measurable_snd)
    (hw.mom_basis f) ?_ : _)
  intro i n
  refine ⟨fromBasis_U .., ?_⟩
  rw [fromBasis_dag]
  exact congrArg (fourierH (h i)) (cancel (h i) (norm_gaussian (h i)) ((ψ i).vec n))

end

/-! ## Joint readings -/

def link (h : ℝ) (w v : Wave E) :=
  transform h w ∘L dag (transform h v)

theorem link_lr (h : ℝ) {v : Wave E} (hv : ‖v‖ = 1) (w u : Wave E) :
    link h w v (transform h v u) = transform h w u :=
  congrArg (transform h w) (cancel h hv u)

theorem link_rl (h : ℝ) {w : Wave E} (hw : ‖w‖ = 1) (v u : Wave E) :
    dag (link h w v) (transform h w u) = transform h v u := by
  rw [link, dag_pair]
  exact link_lr h hw v u

variable {v : ι → Wave E}

/-- A change of window asymptotically commutes with any joint reading. -/
public theorem pair (hw : Suitable l h S P w) (hv : Suitable l h S P v)
    (f : E × E →ᵇ ℂ) (hf : UniformContinuous f) :
    Tendsto (fun i =>
      let T := transform (h i) (w i) ∘L dag (transform (h i) (v i))
      let M := mult (fun z => f ((S i)⁻¹ • z.1, (P i)⁻¹ • z.2))
      M ∘L T - T ∘L M) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, he⟩ := joint (E × E) (E × E) f hf (half_pos hε)
  filter_upwards [hw.hh, hw.good _ (half_pos hδ), hv.good _ (half_pos hδ)] with i hi gw gv
  have hx := (fine_pos hi.1 hi.2.1 gw.norm gw.pos).pair
    (fine_pos hi.1 hi.2.1 gv.norm gv.pos)
  have hp := (fine_mom hi.1 hi.2.2 gw.norm gw.mom).pair
    (fine_mom hi.1 hi.2.2 gv.norm gv.mom)
  rw [add_halves] at hx hp
  rw [fromBasis_pair] at hp
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  exact he ((meas _).comp measurable_fst) ((meas _).comp measurable_fst)
    ((meas _).comp measurable_snd) ((meas _).comp measurable_snd) hx hp

/-- Multiplication preserves the packet range asymptotically, for continuous tests
on the compactification. -/
public theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Five.Packet.preserve_range (hh :
    Tendsto h l (𝓝[>] 0)) (f : C(K E, ℂ)) :
    Tendsto (fun i =>
      let T := transform (h i) (gaussian (h i) : Wave E)
      let M := mult (fun z => f (K.emb z))
      M ∘L T - T ∘L dag T ∘L M ∘L T) l (𝓝 0) := by
  let g := (mkOfCompact f).compContinuous ⟨_, K.continuous_emb⟩
  have hg : UniformContinuous g :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp K.uniformContinuous_emb
  have hw := suitable_gaussian E (S := fun _ => 1) (P := fun _ => 1) hh
    (.of_forall fun _ => ⟨le_rfl, le_rfl⟩)
  have ht := hw.pair hw g hg
  simp only [inv_one, one_smul, Prod.mk.eta] at ht
  refine tendsto_precomp ht fun i u => ⟨transform (h i) (gaussian (h i)) u,
    by rw [norm_transform, norm_gaussian, one_mul], ?_⟩
  symm
  dsimp only
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    cancel _ (norm_gaussian _)]
  rfl

/-- Joint readings have asymptotically window-independent expectations. -/
theorem compare (hw : Suitable l h S (fun _ => 1) w) (hv : Suitable l h S (fun _ => 1) v)
    (nw : ∀ i, ‖w i‖ = 1) (nv : ∀ i, ‖v i‖ = 1) (ψ : ι → State E)
    (f : E × E →ᵇ ℝ) (hf : UniformContinuous f) {a : ℝ} :
    Tendsto (fun i => ∫ z : E × E, f ((S i)⁻¹ • z.1, z.2)
      ∂packetLaw (h i) _ (nw i) (ψ i)) l (𝓝 a) ↔
    Tendsto (fun i => ∫ z : E × E, f ((S i)⁻¹ • z.1, z.2)
      ∂packetLaw (h i) _ (nv i) (ψ i)) l (𝓝 a) := by
  have ht := hw.pair hv (complexify f) (Complex.isometry_ofReal.uniformContinuous.comp hf)
  simp only [inv_one, one_smul] at ht
  have hm i : Measurable (fun z : E × E => ((S i)⁻¹ • z.1, z.2)) :=
    ((meas (S i)).comp measurable_fst).prodMk measurable_snd
  exact (transfer f (T := fun i => link (h i) (w i) (v i))
    (fun i => (ψ i).map (isometry (h i) _ (nv i)))
    (fun i => (ψ i).map (isometry (h i) _ (nw i))) hm hm ht
    (fun i _ => ⟨link_lr _ (nv i) _ _, link_rl _ (nw i) _ _⟩) : _)

end Suitable
end Packet

/-! ## Comparisons for the propagation results -/

namespace Compare
open Packet

variable {ι : Type} {l : Filter ι}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h a τ : ι → ℝ} {ψ : ι → State E} {Λ : ProbabilityMeasure (K E)}

private theorem read {X Y : Type} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {g : X → Y} {μ : ProbabilityMeasure X} {hg : AEMeasurable g μ} (f : Y →ᵇ ℝ) :
    (∫ y, f y ∂μ.map g) = ∫ x, f (g x) ∂μ :=
  integral_map hg f.continuous.aestronglyMeasurable

/-- Sharp marginals have the same weak limits as packet marginals. -/
public theorem scaled_marginals
    (hh : Tendsto h l (𝓝[>] 0)) (ha : ∀ᶠ i in l, 1 ≤ a i)
    (hΛ : Tendsto (fun i => K.scalePush (a i) (husimi (h i) (ψ i))) l (𝓝 Λ)) :
    Tendsto (fun i => K.oneScalePush (a i) (posLaw (ψ i))) l (𝓝 (K.fstLaw Λ)) ∧
    Tendsto (fun i => K.onePush (momLaw (h i) (ψ i))) l (𝓝 (K.sndLaw Λ)) := by
  have hw := suitable_gaussian E (S := a) (P := fun _ => 1) hh
    (ha.mono fun _ hi => ⟨hi, le_rfl⟩)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ
  constructor
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
    simp (disch := fun_prop) only [K.oneScalePush, K.fstLaw, read]
    refine (hw.compare_pos ψ f.toContinuousMap).mp ?_
    have ht' := ht (f.compContinuous .fst)
    simp (disch := fun_prop) only [K.scalePush, read] at ht'
    exact ht'
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
    simp (disch := fun_prop) only [K.onePush, K.sndLaw, read]
    have h := hw.compare_mom ψ f.toContinuousMap (a := ∫ z : K E, f z.2 ∂Λ)
    simp only [spot_one] at h
    refine h.mp ?_
    have ht' := ht (f.compContinuous .snd)
    simp (disch := fun_prop) only [K.scalePush, read] at ht'
    exact ht'

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem at_one (μ : ProbabilityMeasure (E × E)) : K.scalePush 1 μ = K.push μ := by
  unfold K.scalePush K.push
  congr 1
  funext z
  simp [K.scaleEmb]

omit [FiniteDimensional ℝ E] in
omit [BorelSpace E] in
private theorem single_at_one (μ : ProbabilityMeasure E) : K.oneScalePush 1 μ = K.onePush μ := by
  unfold K.oneScalePush K.onePush
  congr 1
  funext x
  simp

public theorem marginals (hh : Tendsto h l (𝓝[>] 0))
    (hΛ : Tendsto (fun i => K.push (husimi (h i) (ψ i))) l (𝓝 Λ)) :
    Tendsto (fun i => K.onePush (posLaw (ψ i))) l (𝓝 (K.fstLaw Λ)) ∧
    Tendsto (fun i => K.onePush (momLaw (h i) (ψ i))) l (𝓝 (K.sndLaw Λ)) := by
  simp only [← at_one] at hΛ
  simpa only [single_at_one] using scaled_marginals hh (.of_forall fun _ => le_rfl) hΛ

public theorem suitable (s : Side)
    (hh : Tendsto h l (𝓝[>] 0)) (ha : ∀ᶠ i in l, 1 ≤ a i)
    (hτ : ∀ᶠ i in l, 0 ≤ τ i) (B : ℝ) (hb : ∀ᶠ i in l, 1 + τ i ≤ B * a i) :
    Packet.Suitable l h a (fun _ => 1) (fun i => (lensWin s (h i) (τ i) : Wave E)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ha, hh.eventually self_mem_nhdsWithin] with i ai hi
    exact ⟨hi, zero_lt_one.trans_le ai, zero_lt_one⟩
  intro δ hδ
  obtain ⟨C, -, hC⟩ := Lens.concentration_mom E δ hδ
  have hz : Tendsto (fun i => Lens.delta (h i)) l (𝓝 0) := Lens.delta_tendsto.comp hh
  have hB := hz.mul_const B
  rw [zero_mul] at hB
  have hC' := hz.const_mul C
  rw [mul_zero] at hC'
  filter_upwards [ha, hτ, hb, hh.eventually (Ioc_mem_nhdsGT zero_lt_one),
    hB.eventually (ge_mem_nhds hδ), hC'.eventually (ge_mem_nhds hδ)] with i ai ti bi hj hBi hCi
  have hpos : Lens.delta (h i) * (1 + τ i) ≤ δ * a i := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left bi (Lens.delta_pos hj.1).le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBi (zero_le_one.trans ai)
  refine ⟨norm_lensWin .., ?_, ?_⟩
  · rw [Lens.concentration_pos E _ _ _ _ hj.1 ti hpos, norm_zero]
    exact hδ.le
  rw [mul_one]
  exact (hC _ _ _ hj ti).trans hCi

/-- Lens and Husimi packet laws have the same weak limits in a compact target,
with spatial scaling if times are unbounded. -/
public theorem replace_uc {Y : Type} [UniformSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {Λ : ProbabilityMeasure Y}
    (s : Side) (hh : Tendsto h l (𝓝[>] 0)) (ha : ∀ᶠ i in l, 1 ≤ a i)
    (hτ : ∀ᶠ i in l, 0 ≤ τ i) (B : ℝ) (hb : ∀ᶠ i in l, 1 + τ i ≤ B * a i)
    (r : E × E → Y) (hr : UniformContinuous r) :
    Tendsto (fun i => K.scaleRead r hr (a i) (husimi (h i) (ψ i))) l (𝓝 Λ) ↔
    Tendsto (fun i => K.scaleRead r hr (a i) (lensLaw s (h i) (τ i) (ψ i))) l (𝓝 Λ) := by
  have hl := suitable (E := E) s hh ha hτ B hb
  have hg := suitable_gaussian E (S := a) (P := fun _ => 1) hh
    (ha.mono fun _ hi => ⟨hi, le_rfl⟩)
  have hm (i) : Measurable (r ∘ fun x : E × E => ((a i)⁻¹ • x.1, x.2)) :=
    hr.continuous.measurable.comp ((measurable_fst.const_smul _).prodMk measurable_snd)
  simp only [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto, K.scaleRead,
    read (hg := (hm _).aemeasurable)]
  refine forall_congr' fun f => ?_
  let g := f.compContinuous ⟨r, hr.continuous⟩
  have hu : UniformContinuous g :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp hr
  exact hg.compare hl (fun _ => norm_gaussian _) (fun _ => norm_lensWin ..) ψ g hu

public theorem scaled_replace (s : Side) (hh : Tendsto h l (𝓝[>] 0))
    (hτ : ∀ᶠ i in l, 0 ≤ τ i) :
    Tendsto (fun i => K.scalePush (1 + τ i) (husimi (h i) (ψ i))) l (𝓝 Λ) ↔
    Tendsto (fun i => K.scalePush (1 + τ i) (lensLaw s (h i) (τ i) (ψ i))) l (𝓝 Λ) := by
  exact replace_uc (a := fun i => 1 + τ i) (ψ := ψ) (Λ := Λ) s hh
    (hτ.mono fun _ hi => le_add_of_nonneg_right hi) hτ 1 (.of_forall fun _ => (one_mul _).ge)
    K.emb K.uniformContinuous_emb

end Compare
end OAI.MathematicalPhysics.NewtonianGravity.Five
