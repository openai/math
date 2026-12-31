module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement
import OAI.Analysis.FixedPoint.Cubical.Schauder
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Dependence
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Assembly
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Local


open OAI.Analysis.FixedPoint.Cubical OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace ViscosityControl

open scoped FastNormed FastVector FastLp FastSob
open Set Filter
open scoped Topology

/-!
## Preparation relative to a boundary: statements (V §17)

These strengthen `Control` and `DiffusionControl`. As there, the families
are continuous; `k ≥ 3`; accuracy is measured in the uniform norm
(with existence through the observation time). `X` indexes inverse viscosities `c`,
e.g. `X` a compact set of positive viscosities, `c` the reciprocal.
`Q` is the spectator parameter space and `A` the boundary where data mustn't be
perturbed.

* Here base data `b` are just of order `k`.
* Impose all smoothness, support, moment and size requirements on the
  **difference** of prepared data `a` from the base data.
* Families have `a = b` on `A`, as long as the target `w` coincides with
  `b` there.
* Can even include inverse viscosity zero if the target equals the base data
  at that endpoint; in the physical-time version we require those values zero
  (recall `Outcome`).
* As usual `Dyadic.inhabited` (in `ViscosityControl.Spectrum`) supplies a
  partition if not interested in size.

Taking positive inverse viscosities gives both versions of V Lemma 17.1.
There if `b` is a family continuous at every Sobolev order, so of course is
`a`.
-/

@[expose] public section

open scoped ENNReal Topology

def RelativeDiffusionControl : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (c : C(X, ℝ)),
    (∀ x, 0 ≤ c x) → Function.Injective c →
  ∀ (Q : Type) [MetricSpace Q] [CompactSpace Q]
    (A : Set Q) (b : C(Q, Sobolev k R3)) (w : C(X × Q, Sobolev k R3)),
    (∀ q, Solenoidal (b q)) → (∀ p, Solenoidal (w p)) →
    (∀ p : X × Q, c p.1 = 0 ∨ p.2 ∈ A → w p = b p.2) →
  ∀ ε > 0,
  ∀ (N : ℕ) (χ : Dyadic) (h : ℝ≥0∞), 2 < h → ∀ β > 0,
  ∀ T : ℝ, 0 < T → ∃ t ∈ Ioo 0 T,
    ∃ (a : C(Q, Sobolev k R3)) (y : C(X × Q, Sobolev k R3)),
      (∀ q, Solenoidal (a q)) ∧ EqOn a b A ∧
      SmoothFamily (a - b) ∧ (∀ q, Launch N χ h β (a q - b q)) ∧
      (∀ p : X × Q, (t : EReal) < SobolevSolution.lifespan 1 (c p.1) (a p.2) ∧
          SobolevSolution.solution 1 (c p.1) (a p.2) t = y p) ∧
      dist y w < ε

def RelativeControl : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] (c : C(X, ℝ)),
    (∀ x, 0 ≤ c x) → Function.Injective c →
  ∀ (Q : Type) [MetricSpace Q] [CompactSpace Q]
    (A : Set Q) (b : C(Q, Sobolev k R3)) (w : C(X × Q, Sobolev k R3)),
    (∀ q, Solenoidal (b q)) → (∀ p, Solenoidal (w p)) →
    (∀ p : X × Q, c p.1 = 0 ∨ p.2 ∈ A → w p = b p.2) →
    (∀ p : X × Q, c p.1 = 0 → w p = 0) →
  ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
  ∀ (N : ℕ) (χ : Dyadic) (h : ℝ≥0∞), 2 < h → ∀ β > 0,
    ∃ (a : C(Q, Sobolev k R3)) (y : C(X × Q, Sobolev k R3)),
      (∀ q, Solenoidal (a q)) ∧ EqOn a b A ∧
      SmoothFamily (a - b) ∧ (∀ q, Launch N χ h β (a q - b q)) ∧
      (∀ p, Solenoidal (y p)) ∧
      (∀ p : X × Q, Outcome (a p.2) (y p) δ (c p.1)) ∧
      dist y w < ε

end

section Clock

open SobolevSolution

variable {k : ℕ}

/-! ## Change of clock -/

private theorem physical (hk : 2 ≤ k) {δ c : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 < c)
    {f g : Sobolev k R3} (h : Goes c (c⁻¹ * δ) f g) :
    (δ : EReal) < lifespan c⁻¹ 1 f ∧ solution c⁻¹ 1 f δ = g := by
  have z : Resize 1 c c⁻¹ 1 1 c⁻¹ 1 :=
    ⟨zero_lt_one, one_ne_zero, inv_pos.mpr hc, zero_lt_one, by simp, by simp [hc.ne']⟩
  have hl := (z.lifespan_iff hk 0 f δ).mpr h.1
  simpa [rescale_one hk, h.2] using And.intro hl (z.solution_eq hk 0 hδ h.1)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {δ ε : ℝ}

/-- Small-data threshold for use in §6. -/
public theorem small_data :
    ∃ η > 0, ∀ ν : ℝ, 0 < ν →
      ∀ f : Sobolev 3 R3, ‖f‖ < η * ν → SobolevSolution.lifespan ν 1 f = ⊤ := by
  obtain ⟨η, hη, h⟩ := Pulse.global_small (m := 3) (by decide)
  refine ⟨η, hη, fun ν hν f hf => ?_⟩
  have hp := inv_pos.mpr hν
  have hl := (h ν⁻¹ f (by
    simpa only [abs_of_pos hp, inv_mul_lt_iff₀ hν, mul_comm ν η])).1
  rw [EReal.eq_top_iff_forall_lt, ← inv_inv ν]
  exact fun t => (EReal.coe_le_coe (le_max_left t 0)).trans_lt
    (physical (k := 3) (by decide) (le_max_right ..) hp ⟨by rw [hl]; exact EReal.coe_lt_top _, rfl⟩).1

private theorem endpoint_family (hk : 2 ≤ (Weight.polynomial k).order) (hδ : 0 < δ)
    (f : C(X, Sobolev k R3)) (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x,
      (δ : EReal) < lifespan c⁻¹ 1 (f x) ∧ ‖solution c⁻¹ 1 (f x) δ‖ < ε := by
  have ht : Tendsto (fun c => √(c * δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h.mul_const δ).sqrt
  filter_upwards [ht.eventually (Pulse.near_heat (m := k) hk ‖f‖ (half_pos hε)),
    (tendsto_inv_nhdsGT_zero.atTop_mul_const hδ).eventually (heat_decay f (half_pos hε)),
    self_mem_nhdsWithin] with c h hf (hc : 0 < c) x
  have e : √(c⁻¹ * δ) * |c| = √(c * δ) := by
    rw [mul_comm, ← Real.sqrt_mul_self_eq_abs, ← Real.sqrt_mul (mul_self_nonneg _),
      mul_assoc, mul_inv_cancel_left₀ hc.ne']
  obtain ⟨hl, he⟩ := h (by positivity) (f.norm_coe_le_norm x) e.le
  rw [dist_eq_norm] at he
  obtain ⟨hl, heq⟩ := physical (k := k) hk hδ.le hc ⟨hl, rfl⟩
  refine ⟨hl, ?_⟩
  rw [heq]
  exact (norm_le_norm_sub_add ..).trans_lt ((add_lt_add he (hf x)).trans_eq (add_halves _))

/-- At any fixed positive physical time and on compact families of data, solutions
exist and decay to zero uniformly for large viscosities (Paper V §2). -/
public theorem infinite_viscosity : Endpoint := by
  intro k hk B hB δ hδ ε hε
  have hk' : 2 ≤ (Weight.polynomial k).order := le_trans (by decide) hk
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let f : C(B, Sobolev k R3) := ⟨_, continuous_subtype_val⟩
  filter_upwards [endpoint_family hk' hδ f hε] with c h x hx using h ⟨x, hx⟩

private theorem continuous_outcomes (hk : 2 ≤ (Weight.polynomial k).order) (hδ : 0 < δ)
    (c : C(X, ℝ)) (hc : ∀ x, 0 ≤ c x) (f : C(X, Sobolev k R3))
    (y : X → Sobolev k R3) (hy : ∀ x, Outcome (f x) (y x) δ (c x)) :
    Continuous y := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases (hc x).eq_or_lt with hz | hp
  · rw [ContinuousAt, (hy x).2 hz.symm, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨a, ha, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (endpoint_family hk hδ f hε)
    filter_upwards [(c.continuous.tendsto x).eventually (gt_mem_nhds (hz.symm.trans_lt ha))]
      with x' hx'
    rw [dist_zero_right]
    rcases (hc x').eq_or_lt with hz' | hp'
    · rwa [(hy x').2 hz'.symm, norm_zero]
    · rw [← ((hy x').1 hp').2]
      exact (h ⟨hp', hx'⟩ x').2
  · have h := ((lwp ℝ hk (inv_pos.mpr hp) 1).jointly
      (c.continuous.continuousAt.inv₀ hp.ne') continuousAt_const
      f.continuous.continuousAt continuousAt_const (fun _ => hδ.le) ((hy x).1 hp).1).2
    exact h.congr (((c.continuous.tendsto x).eventually (lt_mem_nhds hp)).mono
      fun x' hp' => ((hy x').1 hp').2)

/-- Reliability over a short additional physical time.
Near infinite viscosity the corresponding diffusion time may be
large, but there we have global smallness. -/
private theorem remaining (hk : 2 ≤ (Weight.polynomial k).order)
    (c : C(X, ℝ)) (w : C(X, Sobolev k R3)) (hw : ∀ x, c x = 0 → w x = 0)
    (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), w), ∀ x, ∃ y,
      Goes (c x) (max ((c x)⁻¹ * p.1) 0) (p.2 x) y ∧ dist y (w x) < ε := by
  apply ReturningProfiles.eventually_compact
  intro x
  let z := (((0 : ℝ), w), x)
  have hc : ContinuousAt (fun p => c p.2) z := by fun_prop
  have hg : ContinuousAt (fun p => p.1.2 p.2) z := continuousAt_fst.snd.eval continuousAt_snd
  have ht : ContinuousAt (fun p => w p.2) z := by fun_prop
  by_cases hx : c x = 0
  · obtain ⟨η, hη, h⟩ := Pulse.global_small (m := k) hk
    filter_upwards [
      (hc.abs.mul hg.norm).tendsto.eventually (gt_mem_nhds (show _ < η by simpa [z, hx])),
      (hg.norm.add ht.norm).tendsto.eventually
        (gt_mem_nhds (show _ < ε by simpa [z, hw x hx]))] with p hp hd
    obtain ⟨hl, hb⟩ := h _ _ hp
    exact ⟨_, ⟨by rw [hl]; exact EReal.coe_lt_top _, rfl⟩,
      (dist_le_norm_add_norm ..).trans_lt
        ((add_le_add_left (hb _ (le_max_right ..)) _).trans_lt hd)⟩
  · have hs := ((hc.inv₀ hx).mul continuousAt_fst.fst).max (continuousAt_const (y := 0))
    have l := lwp ℝ hk zero_lt_one (c x)
    obtain ⟨hl, hy⟩ := l.jointly continuousAt_const hc hg hs (fun _ => le_max_right ..)
      (by simpa [z] using l.lifespan_pos (w x))
    filter_upwards [hl, (hy.dist ht).eventually
      (gt_mem_nhds (show _ < ε by simpa [z, l.solution_zero]))] with p hp hd
    exact ⟨_, ⟨hp, rfl⟩, hd⟩

/-- Transfer preparation. If we can hit the target approximately
in arbitrarily short diffusion time, we can do so at the prescribed
physical time, provided sufficiently short. -/
private theorem transfer (hk : 2 ≤ (Weight.polynomial k).order)
    (c : C(X, ℝ)) (hc : ∀ x, 0 ≤ c x)
    (w : C(X, Sobolev k R3)) (hw : ∀ x, c x = 0 → w x = 0)
    (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ r > 0, ∃ T > 0, ∀ t ∈ Ioo 0 T,
      ∀ f g : C(X, Sobolev k R3), (∀ x, Goes (c x) t (f x) (g x)) → dist g w < r →
      ∃ y : C(X, Sobolev k R3), (∀ x, Outcome (f x) (y x) δ (c x)) ∧ dist y w < ε := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (remaining hk c w hw hε)
  let C := max 1 ‖c‖
  have hC : 0 < C := lt_max_of_lt_left zero_lt_one
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  obtain ⟨hδ, hδ'⟩ := hδ
  refine ⟨r, hr, _, div_pos hδ hC, ?_⟩
  rintro t ⟨ht, ht'⟩ f g hfg hg
  suffices ∀ x, ∃ v, Outcome (f x) v δ (c x) ∧ dist v (w x) < ε by
    choose y hy hd using this
    exact ⟨⟨y, continuous_outcomes hk hδ c hc f y hy⟩, hy,
      (ContinuousMap.dist_lt_iff hε).mpr hd⟩
  intro x
  rcases (hc x).eq_or_lt with hz | hp
  · exact ⟨0, ⟨fun h => (h.ne hz).elim, fun _ => rfl⟩, by
      rw [hw x hz.symm, dist_self]; positivity⟩
  have hc' : c x ≤ C :=
    (le_abs_self _).trans ((c.norm_coe_le_norm x).trans (le_max_right ..))
  -- Continue for an extra δ - c x * t of physical time.
  have hd : 0 ≤ δ - c x * t := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hc' ht.le).trans
    ((le_div_iff₀' hC).mp ht'.le))
  have near : dist (δ - c x * t, g) (0, w) < r := by
    rw [Prod.dist_eq]
    refine max_lt ?_ hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd]
    exact (sub_le_self _ (mul_nonneg hp.le ht.le)).trans_lt hδ'
  obtain ⟨v, hv, he⟩ := h near x
  have hs := Goes.trans hk ht.le (le_max_right ..) (hfg x) hv
  rw [max_eq_left (mul_nonneg (by positivity) hd), mul_sub, inv_mul_cancel_left₀ hp.ne',
    add_sub_cancel] at hs
  exact ⟨v, ⟨fun _ => physical (k := k) hk hδ.le hp hs, fun hz => (hp.ne' hz).elim⟩, he⟩

/-- Reduction to diffusion time by `transfer`. -/
theorem relative_control_of_diffusion (d : RelativeDiffusionControl) : RelativeControl := by
  intro k hk X _ _ c₀ hc₀ hi Q _ _ A b w hb hw hz hw' ε hε
  let c : C(X × Q, ℝ) := ⟨_, c₀.continuous.comp continuous_fst⟩
  have hc (x) : 0 ≤ c x := hc₀ _
  have hk' : 2 ≤ (Weight.polynomial k).order := le_trans (by decide) hk
  have hp := d k hk X c₀ hc₀ hi Q A b w hb hw hz
  filter_upwards [transfer hk' c hc w hw' hε, self_mem_nhdsWithin]
    with δ transfer hδ N χ h hh β hβ
  obtain ⟨r, hr, T, hT, transfer⟩ := transfer
  obtain ⟨t, ht, a, g, ha, he, hs, hl, hg, hd⟩ := hp r hr N χ h hh β hβ T hT
  let f : C(X × Q, Sobolev k R3) := ⟨_, a.continuous.comp continuous_snd⟩
  obtain ⟨y, hy, hd⟩ := transfer t ht f g hg hd
  refine ⟨a, y, ha, he, hs, hl, fun x => ?_, hy, hd⟩
  rcases (hc x).eq_or_lt with hz | hp
  · rw [(hy x).2 hz.symm]
    exact (HartleySpace.solenoidal_iff _).mpr (map_zero _)
  · obtain ⟨hlife, he⟩ := (hy x).1 hp
    rw [← he]
    exact (lwp ℝ hk' (inv_pos.mpr hp) 1).solenoidal (ha x.2)
      (le_of_lt hδ) hlife

end Clock

/-! ## Preparation -/

/-- Preparation relative to a boundary, in diffusion time (V Lemma 17.1). -/
public theorem relative_diffusion : RelativeDiffusionControl := by
  intro k hk X _ _ c hc hi Q _ _ A b w hb hw hz ε hε N χ h hh β hβ T hT
  let p : Assembly k X Q := ⟨hk, c, A, χ, h, hh⟩
  let f := b.comp (ContinuousMap.snd (α := X))
  have cheap : w - f ∈ p.cheap := by
    refine p.target hc hi _ ?_ ?_
    · intro x
      change Solenoidal ((w x - b x.2) : Sobolev k R3)
      rw [HartleySpace.solenoidal_iff, map_sub, (HartleySpace.solenoidal_iff _).mp (hw x),
        (HartleySpace.solenoidal_iff _).mp (hb x.2)]
    · exact fun x h => sub_eq_zero.mpr (hz x h)
  have hm : f + (w - f) ∈ Metric.ball w ε := by simpa
  obtain ⟨t, ht, d, hd, hd₀, hl, y, hy, hs⟩ :=
    p.realize f _ cheap N hβ hT Metric.isOpen_ball hm
  refine ⟨t, ⟨hs.1, ht⟩, b + d, y, fun q => ?_, fun q hq => ?_, by simpa,
    fun q => by simpa using hl q, hs.2, hy⟩
  · rw [HartleySpace.solenoidal_iff, ContinuousMap.add_apply, map_add,
      (HartleySpace.solenoidal_iff _).mp (hb q), (HartleySpace.solenoidal_iff _).mp (hl q).solenoidal]
  · simp [hd₀ q hq]

/-- Preparation relative to a boundary, at a common physical time. -/
public theorem relative_preparation : RelativeControl :=
  relative_control_of_diffusion relative_diffusion

/-- Paper V §4, preparation in diffusion time. -/
public theorem diffusion_preparation : DiffusionControl := by
  intro k hk K _ hK Q _ _ w hw hz ε hε N χ h hh β hβ T hT
  obtain ⟨t, ht, a, y, -, -, hs, hl, hy, hd⟩ :=
    relative_diffusion k hk K ⟨_, continuous_subtype_val⟩
      (fun x => hK x.property) Subtype.val_injective Q ∅ 0 w
      (fun _ => (HartleySpace.solenoidal_iff _).mpr (map_zero _)) hw
      (fun x hx => hz x (hx.resolve_right (notMem_empty _)))
      ε hε N χ h hh β hβ T hT
  exact ⟨t, ht, a, y, by simpa using hs, by simpa using hl, hy, hd⟩

/-- Paper V, simultaneous preparation at a common physical time,
with size and moments. -/
public theorem simultaneous_preparation : Control := by
  intro k hk K _ hK Q _ _ w hw hz ε hε
  filter_upwards [relative_preparation k hk K ⟨_, continuous_subtype_val⟩
      (fun x => hK x.property) Subtype.val_injective Q ∅ 0 w
      (fun _ => (HartleySpace.solenoidal_iff _).mpr (map_zero _)) hw
      (fun x hx => hz x (hx.resolve_right (notMem_empty _)))
      hz ε hε] with δ hδ N χ h hh β hβ
  obtain ⟨a, y, -, -, hs, hl, hy⟩ := hδ N χ h hh β hβ
  exact ⟨a, y, by simpa using hs, by simpa using hl, hy⟩

/-! ## Exact observations -/

open Metric

/-- Removing finitely many errors by Brouwer, for the exact-observation statements
of Paper V. Thicken the target `w` into a continuous family `W`. Any continuous
realization of all these targets to sufficient accuracy gets the reading `L w`
exactly right somewhere. -/
public theorem exact_reading
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (w : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∃ δ > 0, ∃ W : closedBall (0 : F) r → E, Continuous W ∧
      (∀ p, dist (W p) w < ε) ∧
      ∀ V : closedBall (0 : F) r → E, Continuous V → (∀ p, dist (V p) (W p) < δ) →
        ∃ p, L (V p) = L w := by
  -- Lift readings in the range.
  have : ∃ J : F →L[ℝ] E, ∀ x, L (J (L x)) = L x := by
    let l := L.toLinearMap
    obtain ⟨i, hi⟩ := l.rangeRestrict.exists_rightInverse_of_surjective l.range_rangeRestrict
    obtain ⟨j, hj⟩ := LinearMap.exists_extend i
    rw [← hj] at hi
    exact ⟨j.toContinuousLinearMap, fun x =>
      congrArg Subtype.val (LinearMap.congr_fun hi (l.rangeRestrict x))⟩
  obtain ⟨J, hJ⟩ := this
  let Fw p := w + J p
  have hc : Continuous Fw := continuous_const.add J.continuous
  have hv : Fw ⁻¹' ball w ε ∈ 𝓝 (0 : F) :=
    hc.continuousAt (by simpa [Fw] using ball_mem_nhds w hε)
  obtain ⟨r, hr, hm⟩ := nhds_basis_closedBall.mem_iff.mp hv
  obtain ⟨δ, hδ, hL⟩ := uniformContinuous_iff.mp L.uniformContinuous r hr
  let W : closedBall (0 : F) r → E := fun p => Fw p
  have hW : Continuous W := hc.comp continuous_subtype_val
  refine ⟨r, hr, δ, hδ, W, hW, fun p => hm p.property, ?_⟩
  intro V hcV hV
  -- The reading error is a self-map of the parameter ball.
  let map (p : closedBall (0 : F) r) : closedBall (0 : F) r :=
    ⟨L (W p - V p), by
      rw [mem_closedBall, map_sub, dist_zero_right, ← dist_eq_norm]
      exact (hL ((dist_comm ..).trans_lt (hV p))).le⟩
  have hcmap : Continuous map :=
    (L.continuous.comp (hW.sub hcV)).subtype_mk _
  obtain ⟨p, hp⟩ := schauder_fixed_point ⟨_, mem_closedBall_self hr.le⟩
    (convex_closedBall ..) (isCompact_closedBall ..) hcmap
  have fix : L (w + J p - V p) = p := congrArg Subtype.val hp
  have lift : L (J p) = p := by rw [← fix, hJ]
  rw [map_sub, map_add, lift, add_comm, add_sub_assoc] at fix
  exact ⟨p, (sub_eq_zero.mp (add_eq_left.mp fix)).symm⟩

/-- Paper V, exact observations at a regular time. -/
public theorem exact_observations : Readings := by
  intro k hk K instK hK w F _ _ _ L ε hε
  obtain ⟨r, _, η, hη, W, hW, hnear, hexact⟩ := exact_reading L w (ε / 2) (half_pos hε)
  -- Use simultaneous preparation on the thickened target.
  let Q := Metric.closedBall (0 : F) r
  let target : C(K × Q, Sobolev k R3) :=
    ⟨fun x => (W x.2).val x.1,
      ((continuous_subtype_val.comp hW).comp continuous_snd).eval continuous_fst⟩
  have hprep := simultaneous_preparation k hk K hK Q target
    (fun x => (HartleySpace.solenoidal_iff _).mpr ((W x.2).property.1 x.1))
    (fun x => (W x.2).property.2 x.1)
    _ (lt_min hη (half_pos hε))
  filter_upwards [hprep] with δ hδ N χ h hh β hβ
  obtain ⟨a, y, hs, ha, hy, hout, hd⟩ := hδ N χ h hh β hβ
  -- Split the resulting family of outcomes into single curves.
  let slice : C(Q, C(K, Sobolev k R3)) := (y.comp ⟨_, continuous_swap⟩).curry
  let Y (q : Q) : curves k K :=
    ⟨slice q, fun c => (HartleySpace.solenoidal_iff _).mp (hy _), fun c => (hout (c, q)).2⟩
  have hY : Continuous Y := slice.continuous.subtype_mk _
  have hdist (q : Q) : dist (Y q) (W q) < min η (ε / 2) := by
    refine lt_of_le_of_lt ?_ hd
    change dist (slice q) (W q).val ≤ _
    exact (ContinuousMap.dist_le dist_nonneg).mpr fun c =>
      ContinuousMap.dist_apply_le_dist (f := y) (g := target) (c, q)
  -- Remove the error from the readings.
  obtain ⟨q, hq⟩ := hexact Y hY (fun q => (lt_min_iff.mp (hdist q)).1)
  obtain ⟨_, hK, hsupp⟩ := hs.support
  refine ⟨a q, Y q, hs.smooth q, .of_support_subset_isCompact hK (hsupp q), ha q,
    fun c => hout (c, q), (dist_triangle _ (W q) _).trans_lt ?_, hq⟩
  exact (add_lt_add (lt_min_iff.mp (hdist q)).2 (hnear q)).trans_eq (add_halves _)

end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
