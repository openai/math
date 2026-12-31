module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP.ContextQP

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Interpolation in the two physical half-spaces

For the packet estimates (ADS `yescape`). Passing from the doubled
representative to the true field requires a little care with localization,
small errors, and the reflection seam. We interpolate right up to the closed
sides of the seam.

* `drill`: from an L² estimate on the spatial half-ball and a top derivative
  estimate deduce a point estimate. Work in charts adapted to the seam, sample
  on an inward ray, extrapolate to the base point. Time variants `pullback`,
  `drill4`.
* Away from the seam (in the “booth”), L² agreement improves to pointwise
  agreement (`wire_diff`, `wireA_diff`). `signal` is a smooth version there
  up to negligible errors, with good estimates for all fixed derivative
  orders. Useful also in the core.
* `sound`: in a whole enlarged patch, spatial RMS control at the
  slightly sub-wavelength scale `pitchfork` implies a point estimate. Use
  high order; for small patch radius one needs a better approximation than
  the original field jets offer, and here the booth argument applies.
  `fill` allows for exceptional times for absolute estimates.
* `recede`: once one has an enlarged point estimate for the full field,
  use `drill4` and the first-order structure for a better point estimate
  on the connection.

All L² bounds can be read as outer bounds (integrable square majorants).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Years Ultra Set Filter Action RM Micro MeasureTheory
open Gauge (L2)
open scoped Years.TimePrice
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section Geometry

section Extrap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {b : Budget} {A : Hy ℝ}

private theorem worst {f : E → F} (h : ContDiff ℝ ∞ f) (x w : E) :
    ∃ s ∈ Icc (0:ℝ) 1, ‖f (x+w) - f x‖ ≤ ‖fderiv ℝ f (x+s•w)‖ * ‖w‖ := by
  have k : IsCompact (segment ℝ x (x+w)) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨z, hz, m⟩ := k.exists_isMaxOn ⟨_, left_mem_segment ..⟩
    (h.continuous_fderiv (by decide)).norm.continuousOn
  have le := (convex_segment x (x+w)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => h.differentiable (by decide) y) (fun _ hy => m hy)
    (left_mem_segment ..) (right_mem_segment ..)
  rw [segment_eq_image', add_sub_cancel_left] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  rw [add_sub_cancel_left] at le
  exact ⟨s, hs, le⟩

private theorem kInf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top

private theorem worstΔ {f : E → F} (h : ContDiff ℝ ∞ f) (x w : E) (n : ℕ) :
    ∃ s ∈ Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ n ((fun y => f (y+w)) - f) x‖ * ‖w‖ ^ n ≤
      ‖iteratedFDeriv ℝ (n+1) f (x+s•w)‖ * ‖w‖ ^ (n+1) := by
  have g : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) :=
    h.iteratedFDeriv_right (by
      rw [← WithTop.coe_natCast, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨s, hs, le⟩ := worst g x w
  rw [norm_fderiv_iteratedFDeriv] at le
  have h' := h.of_le (kInf n)
  have a : ContDiff ℝ n (fun y => f (y+w)) := h'.comp (contDiff_id.add contDiff_const)
  rw [iteratedFDeriv_sub_apply a.contDiffAt h'.contDiffAt, iteratedFDeriv_comp_add_right]
  refine ⟨s, hs, ?_⟩
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right le (by positivity)

/-- Extrapolation by finite differences, inducting with the first
difference function. -/
theorem extrap {f : Hy (E → F)} {x w : Hy E} (n : ℕ)
    (smooth : Ev (ContDiff ℝ ∞ f))
    (samples : ∀ k : ℕ, k ∈ Icc 1 n → ‖f (x + (k:ℝ) • w)‖ ≲[b] A)
    (high : ∀ t : Hy ℝ, Ev (t ∈ Icc (0:ℝ) n) →
      ‖iteratedFDeriv ℝ n f (x+t•w)‖ * ‖w‖ ^ n ≲[b] A) :
    ‖f x‖ ≲[b] A := by
  induction n generalizing f with
  | zero =>
    simpa only [zero_smul, add_zero, norm_iteratedFDeriv_zero, pow_zero, mul_one] using
      high 0 (.of_forall ⟨le_rfl, by positivity⟩)
  | succ n ih =>
    have h : ‖f (x+w) - f x‖ ≲[b] A := by
      refine ih (f := (fun y => f (y+w)) - f)
        (smooth.mono fun g => (g.comp (contDiff_id.add contDiff_const)).sub g) ?_ ?_
      · rintro k ⟨k1, kn⟩
        have g := samples (k+1) ⟨by omega, by omega⟩
        simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, ← add_assoc] at g
        simp only [Pi.sub_apply]
        vgrow [g, samples k ⟨k1, by omega⟩]
      · intro t ht
        obtain ⟨s, g⟩ := ev_exists.mp (smooth.mono fun g => worstΔ g (x+t•w) w n)
        have h := high (t+s) ((ht.and g).mono fun a =>
          ⟨add_nonneg a.1.1 a.2.1.1, by
            rw [Nat.cast_succ]
            exact add_le_add a.1.2 a.2.1.2⟩)
        simp only [add_smul, ← add_assoc] at h
        exact (Budget.Bound.of_le (.of_forall (by intros; positivity)) g.right).trans h
    have g := samples 1 ⟨le_rfl, by omega⟩
    simp only [Nat.cast_one, one_smul] at g
    have : ‖f (x+w) - (f (x+w)-f x)‖ ≲[b] A := by vgrow [g, h]
    simpa only [sub_sub_cancel] using this

end Extrap

section Picking

variable {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]

private theorem pick_low {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} {r : ℝ} (hf : L2 μ f r)
    (m : 0 < μ.real univ) {P : X → Prop} (p : ∀ᵐ x ∂μ, P x) :
    ∃ x, P x ∧ ‖f x‖ * √(μ.real univ) ≤ r := by
  obtain ⟨hr, g, i, d, l⟩ := hf
  change ∫ x, g x ∂μ ≤ r^2 at l
  by_contra! h
  let c := r^2 / μ.real univ
  have gt : ∀ᵐ x ∂μ, 0 < g x - c := by
    filter_upwards [p, d] with x hx g
    change ‖f x‖ ^ 2 ≤ _ at g
    unfold c
    price [h x hx, hr, g, m]
  have ge := gt.mono fun _ a => a.le
  have le : ∫ x, g x - c ∂μ ≤ 0 := by
    rwa [integral_sub i (integrable_const c), integral_const, smul_eq_mul, sub_nonpos,
      mul_div_cancel₀ _ m.ne']
  have e := (integral_eq_zero_iff_of_nonneg_ae ge (i.sub (integrable_const c))).mp
    (le.antisymm (integral_nonneg_of_ae ge))
  have : (ae μ).NeBot := ae_neBot.mpr (by rintro rfl; simp at m)
  obtain ⟨_, a, g⟩ := (e.and gt).exists
  exact g.ne' a

variable {b : Budget} {A : Hy ℝ}

theorem pick {μ : Hy (Measure X)} {f : Hy (X → E)}
    (h : f ≲g[b, L2 μ] A)
    (fin : Ev (IsFiniteMeasure μ)) (m : Ev (0 < μ.real univ))
    {P : Hy (X → Prop)} (p : Ev (∀ᵐ x ∂μ, P x)) :
    ∃ x : Hy X, Ev (P x) ∧ ‖f x‖ * √(μ.real univ) ≲[b] A := by
  obtain ⟨r, a, l⟩ := h
  obtain ⟨x, hx⟩ := ev_exists.mp ((fin.and (m.and (p.and a))).mono fun ⟨_, mp, hp, h⟩ =>
    pick_low h mp hp)
  exact ⟨x, hx.left, (Budget.Bound.of_le (.of_forall (by intros; positivity)) hx.right).trans l⟩

private theorem pick_samples {μ : Measure X} [IsFiniteMeasure μ]
    (m : 0 < μ.real univ) {P : X → Prop} (p : ∀ᵐ x ∂μ, P x)
    {ι : Type} {t : Finset ι} {f : Hy (ι → X → E)}
    (h : ∀ i ∈ t, f i ≲g[b, L2 μ] A) :
    ∃ x : Hy X, Ev (P x) ∧ ∀ i ∈ t, ‖f i x‖ ≲[b] A := by
  obtain ⟨x, xp, a⟩ := pick (GBound.lsum (u := fun i x => ‖f i x‖)
    (fun i hi => (h i hi).lnorm))
    (.of_forall inferInstance) (.of_forall m) (.of_forall p)
  refine ⟨x, xp, fun i hi => ?_⟩
  have l : Ev (‖f i x‖ ≤ ∑ j ∈ t, ‖f j x‖) :=
    .of_forall (Finset.single_le_sum (fun j _ => norm_nonneg (f j x)) hi)
  simp only [Real.norm_eq_abs] at a
  ugrow [a, l, m]

end Picking

section Transport

variable [LocalGeoAPI]

def chartBox := Metric.closedBall (0 : V 3) (25/64)

theorem transport : ∃ C : ℝ, 0 < C ∧ ∀ s : SPatch,
    (volume.restrict chartBox).map s.pt ≤ ENNReal.ofReal C • area3 := by
  let s₀ : SPatch := ⟨true⟩
  have k : IsCompact chartBox := isCompact_closedBall ..
  obtain ⟨z, -, m⟩ := k.exists_isMinOn ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    s₀.contDiff_half.continuous.continuousOn
  let C := (s₀.half z ^ 2)⁻¹
  have p := s₀.half_pos z
  have hp : 0 < C := by unfold C; positivity
  refine ⟨C, hp, fun s => Measure.le_iff.mpr fun t ht => ?_⟩
  let u := s.pt ⁻¹' t ∩ chartBox
  have mj := s.cd_pt.continuous.measurable
  have hu : MeasurableSet u := (mj ht).inter k.measurableSet
  have fin : volume u ≠ ⊤ := (measure_mono inter_subset_right |>.trans_lt k.measure_lt_top).ne
  have small (x) (hx : x ∈ u) : ‖x‖ ≤ 25/64 :=
    (dist_zero_right x).symm.trans_le hx.2
  have hi := (s.integrableOn_pt hu small (fun _ => C)).mp (integrable_const C)
  let v := {q | s.valid q ∧ s.loc q ∈ u}
  have sub : v ⊆ t := fun q g => s.pt_loc g.1 ▸ g.2.1
  have le : volume.real u ≤ C * area3.real v := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, s.integral_pt hu small]
    calc
      _ = ∫ _ in u, (1:ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ _ := by
        refine integral_mono_ae (integrableOn_const fin) hi ?_
        filter_upwards [ae_restrict_mem hu] with x hx
        change 1 ≤ s₀.half x ^ 2 * C
        unfold C
        price [show s₀.half z ≤ s₀.half x from m hx.2, p]
  rw [Measure.map_apply mj ht, Measure.restrict_apply (mj ht), Measure.smul_apply, smul_eq_mul]
  apply le_trans _ (mul_le_mul_right (measure_mono sub) _)
  rw [← ENNReal.toReal_le_toReal fin
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]
  exact le

omit [LocalGeoAPI] in
theorem local_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a : ENNReal} {f : X → Y}
    (mf : Measurable f) (le : μ.map f ≤ a • ν)
    {s : Set X} {t : Set Y} (mt : MeasurableSet t) (h : MapsTo f s t) :
    (μ.restrict s).map f ≤ a • ν.restrict t := by
  rw [← Measure.restrict_smul]
  apply le_trans _ (Measure.restrict_mono (s := t) subset_rfl le)
  rw [Measure.restrict_map mf mt]
  exact Measure.map_mono (Measure.restrict_mono h le_rfl) mf

/-- Transfer for a Euclidean sample change followed by sphere placement. -/
theorem chart_transport :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : SPatch)
      (α : V 3 → V 3), Measurable α →
      ∀ (d : ℝ), 0 ≤ d → volume.map α ≤ ENNReal.ofReal d • volume →
      ∀ (D : Set (V 3)) (T : Set S3), MeasurableSet T →
      MapsTo α D chartBox → MapsTo (s.pt ∘ α) D T →
      (volume.restrict D).map (s.pt ∘ α) ≤
        ENNReal.ofReal (d*C) • area3.restrict T := by
  obtain ⟨C, p, k⟩ := transport
  refine ⟨C, p, ?_⟩
  intro s α m d pd le D T mt ma mb
  have mp := s.cd_pt.continuous.measurable
  have h : (volume.restrict D).map (s.pt ∘ α) ≤ ENNReal.ofReal (d*C) • area3 := by
    rw [← Measure.map_map mp m, ENNReal.ofReal_mul pd, mul_smul]
    apply le_trans (Measure.map_mono
      (local_map m le Metric.isClosed_closedBall.measurableSet ma) mp)
    rw [Measure.map_smul (hf := mp.aemeasurable)]
    exact fun t => mul_le_mul_right ((k s) t) _
  simpa only [Measure.restrict_restrict_of_subset subset_rfl] using
    local_map (mp.comp m) h mt mb

omit [LocalGeoAPI] in
theorem shift_map (x : V 3) {r : ℝ} (p : 0 < r) :
    volume.map (fun v => x + r • v) = ENNReal.ofReal ((r^3)⁻¹) • volume := by
  change Measure.map ((fun v => x + v) ∘ (fun v => r • v)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ p.ne',
    Measure.map_smul (hf := by fun_prop), map_add_left_eq_self,
    show Module.finrank ℝ (V 3) = 3 from by simp [V],
    abs_of_pos (by positivity)]

theorem transfer {E : Type} [NormedAddCommGroup E] {b : Budget} {A d : Hy ℝ}
    {s : Hy SPatch} {α : Hy (V 3 → V 3)}
    {D : Hy (Set (V 3))} {T : Hy (Set S3)}
    {f : Hy (S3 → E)}
    (hf : f ≲g[b, L2 (area3.restrict T)] A)
    (pd : Ev (0 ≤ d)) (m : Ev (Measurable α))
    (le : Ev (volume.map α ≤ ENNReal.ofReal d • volume))
    (mt : Ev (MeasurableSet T))
    (h : Ev (∀ x ∈ D, α x ∈ chartBox ∧ s.pt (α x) ∈ T)) :
    (fun x => f (s.pt (α x))) ≲g[b, L2 (volume.restrict D)] √d * A := by
  obtain ⟨C, p, g⟩ := chart_transport
  apply (hf.lmap_scale (pd.mono fun p' => mul_nonneg p' p.le)
    (m.mono fun m => (s.cd_pt.continuous.measurable.comp m).aemeasurable) ?_).trans
  · change √(d*C) * _ ≲[b] _
    ugrow [pd, p]
  · filter_upwards [pd, m, le, mt, h] with i p m le mt h
    exact g _ _ m _ p le _ _ mt (fun _ a => (h _ a).1) (fun _ a => (h _ a).2)

end Transport

theorem chart (s : Patch) (t : ℝ) (x : V 3) :
    s.pt (tx t x) = (s.t + 8*t, s.sp.pt x) := by
  have h : space (tx t x) = x := by funext; simp [space, tx]
  rw [Patch.pt, h]
  rfl

/-- The portion of a spatial ball strictly inside side `b`. -/
def half (b : Bool) (x : S3) (h : ℝ) :=
  {q : S3 | 0 < sign b * S3.z q} ∩ Metric.closedBall x h

theorem mhalf (b x h) : MeasurableSet (half b x h) :=
  (isOpen_lt continuous_const
    (continuous_const.mul (S3.cm_z (k := 0)).continuous)).measurableSet.inter
    Metric.isClosed_closedBall.measurableSet

theorem side_iff (b : Bool) (p : ESU) :
    side b p ↔ 0 ≤ sign b * S3.z p.2 := by
  cases b <;> simp [side, sign, ESU.z]

theorem half_side (t : ℝ) {b q x h} (a : q ∈ half b x h) : side b (t, q) :=
  (side_iff ..).mpr a.1.le

private def inward (b : Bool) :=
  {v : V 3 | 0 < sign b * v 2} ∩ Metric.ball 0 1

private theorem inward_ok (b) :
    MeasurableSet (inward b) ∧ 0 < volume (inward b) ∧ volume (inward b) < ⊤ := by
  have o : IsOpen (inward b) :=
    (isOpen_lt continuous_const (by fun_prop)).inter Metric.isOpen_ball
  refine ⟨o.measurableSet, o.measure_pos _ ?_,
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
  refine ⟨Pi.single 2 (sign b / 2), ?_, ?_⟩
  · cases b <;> norm_num [sign]
  · rw [Metric.mem_ball, dist_zero_right, Pi.norm_single, Real.norm_eq_abs]
    cases b <;> norm_num [sign]

variable [LocalGeoAPI]

private theorem up {s : SPatch} {b : Bool} {x v : V 3}
    (hx : 0 ≤ sign b * S3.z (s.pt x))
    (hv : 0 < sign b * v 2) {t : ℝ} (p : 0 < t) :
    0 < sign b * S3.z (s.pt (x + t • v)) := by
  rw [s.z_pt] at hx ⊢
  show 0 < sign b * (_ * (16 * (x 2 + t * v 2)))
  price [hx, hv, p, sph.factor_pos ((16:ℝ) • x), sph.factor_pos ((16:ℝ) • (x+t•v))]

private theorem drill_geometry (n : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : SPatch) (b : Bool) (x : V 3),
      ‖x‖ ≤ 1/16 → 0 ≤ sign b * S3.z (s.pt x) →
      ∀ v ∈ inward b, ∀ r ∈ Ioc (0:ℝ) n, ∀ h ∈ Ioc (0:ℝ) 1,
        x + (r*(d*h)) • v ∈ chartBox ∧
        s.pt (x + (r*(d*h)) • v) ∈ half b (s.pt x) h := by
  obtain ⟨C, p, g⟩ := SPatch.dist_pt
  let d := ((n+1)*(C+10))⁻¹
  have dp : 0 < d := by unfold d; positivity
  refine ⟨d, dp, ?_⟩
  rintro s b x hx hz v hv r ⟨rp, rn⟩ h ⟨hp, h1⟩
  have v1 : ‖v‖ < 1 := (dist_zero_right v).symm.trans_lt hv.2
  let w := (r*(d*h)) • v
  have small : ‖w‖ ≤ h / (C+10) := by
    unfold w d
    rw [norm_smul]
    price [p, v1, rp, rn, hp]
  have a : ‖x+w‖ ≤ 25/64 := (norm_add_le _ _).trans (by price [hx, p, small, h1])
  refine ⟨(dist_zero_right _).trans_le a, up hz hv.1 (by positivity), ?_⟩
  apply (g s (x+w) x a (hx.trans (by norm_num))).1.trans
  rw [add_sub_cancel_left]
  price [small, p, hp]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Budget} {A h : Hy ℝ}

/-- Control of chart derivatives on a ball, restricted to a closed side. -/
def EdgeJet (B : Budget) (A : Hy ℝ) (b : Bool) (p : Hy ESU)
    (h : Hy ℝ) (n : ℕ) (f : Hy (ESU → E)) : Prop :=
  ∀ (s : Hy Patch) (y : Hy (V 4)), Ev (‖y‖ ≤ 25/64) →
    Ev (side b (s.pt y)) → Ev (dist (s.pt y) p ≤ h) →
    ‖iteratedFDeriv ℝ n (fun z => f (s.pt z)) y‖ * h^n ≲[B] A

omit [NormedSpace ℝ E] in
private theorem drill_picks {g : Hy (S3 → E)}
    {s : Hy SPatch} {x : Hy (V 3)} {b : Bool}
    (n : ℕ) (hp : Ev (0 < h))
    (slice : g ≲g[B, L2 (area3.restrict (half b (s.pt x) h))] h ^ (1.5:ℝ) * A)
    {d : ℝ} (pd : 0 < d)
    (geom : Ev (∀ v ∈ inward b, ∀ r ∈ Ioc (0:ℝ) n,
      x + (r*(d*h)) • v ∈ chartBox ∧
      s.pt (x + (r*(d*h)) • v) ∈ half b (s.pt x) h)) :
    ∃ v : Hy (V 3), Ev (v ∈ inward b) ∧ ∀ k ∈ Finset.Icc 1 n,
      ‖g (s.pt (x+((k:ℝ)*(d*h)) • v))‖ ≲[B] A := by
  obtain ⟨m, p, fin⟩ := inward_ok b
  have : IsFiniteMeasure (volume.restrict (inward b)) :=
    ⟨by simpa only [Measure.restrict_apply_univ]⟩
  refine pick_samples (μ := volume.restrict (inward b)) ?_ (ae_restrict_mem m)
    (f := fun k v => g (s.pt (x+((k:ℝ)*(d*h)) • v))) (t := Finset.Icc 1 n) ?_
  · rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos p.ne' fin.ne
  intro k hk
  obtain ⟨kp, kn⟩ := Finset.mem_Icc.mp hk
  have kz : 0 < (k:ℝ) := by positivity
  apply (transfer slice ?_ ?_
    (hp.mono fun g => (shift_map x (r := k*(d*h)) (by positivity)).le)
    (.of_forall (mhalf ..))
    (geom.mono fun g v hv => g v hv k ⟨kz, by exact_mod_cast kn⟩)).trans
  · ugrow [hp, pd, kz]
  · exact hp.mono fun p => by positivity
  · refine .of_forall ?_
    intro
    fun_prop

variable {b : Bool} {p : Hy ESU} {f : Hy (ESU → E)}

theorem drill
    (point : Ev (side b p)) (hp : Ev (0 < h)) (hs : Ev (h ≤ 1))
    (smooth : Ev (Cm ESU ∞ f)) {n : ℕ} (high : EdgeJet B A b p h n f)
    (slice : (fun q => f (p.1, q))
      ≲g[B, L2 (area3.restrict (half b p.2 h))] h ^ (1.5:ℝ) * A) :
    ‖f p‖ ≲[B] A := by
  -- Choose charts exactly, not just eventually.
  let s : Hy SPatch := (SPatch.cover p.2).choose
  let x : Hy (V 3) := (SPatch.cover p.2).choose_spec.choose
  have hx [UIdx] : ‖x‖ ≤ 1/16 := (SPatch.cover p.2).choose_spec.choose_spec.1
  have e [UIdx] : s.pt x = p.2 := (SPatch.cover p.2).choose_spec.choose_spec.2
  obtain ⟨d, pd, a⟩ := drill_geometry n
  have geom := (point.and (hp.and hs)).mono fun g v hv r hr =>
    a s b x hx (by rw [e]; exact (side_iff ..).mp g.1) v hv r hr h g.2
  obtain ⟨v, hv, g⟩ := drill_picks n hp
    (g := fun q => f (p.1, q)) (by simpa only [e] using slice) pd geom
  let c : Hy Patch := ⟨s, p.1⟩
  let w : Hy (V 4) := tx 0 ((d*h) • v)
  have wh : ‖w‖ ≲[B] h := by
    have g : Ev (‖v‖ < 1) := hv.mono fun g => (dist_zero_right v).symm.trans_lt g.2
    simp only [w, norm_tx, norm_zero, norm_smul, Real.norm_eq_abs]
    price [g, hp]
  have chart0 [UIdx] (y) : c.pt (tx 0 y) = (p.1, s.pt y) := by
    rw [chart, mul_zero, add_zero]
  have txw [UIdx] (r : ℝ) : tx 0 x + r • w = tx 0 (x+(r*(d*h)) • v) := by
    rw [← tx_smul, ← tx_add, mul_zero, add_zero, smul_smul]
  suffices ‖f (c.pt (tx 0 x))‖ ≲[B] A by simpa only [chart0, e] using this
  refine extrap (f := fun z => f (c.pt z)) (w := w) n
    (smooth.mono fun g => contDiff_iff_contDiffAt.mpr fun _ =>
      (c.cmAt_pt le_rfl).mp g.cmAt) ?_ ?_
  · intro k hk
    simpa only [txw, chart0] using g k (Finset.mem_Icc.mpr hk)
  intro r hr
  let y : Hy (V 4) := tx 0 x + r • w
  have hy : Ev (‖y‖ ≤ 25/64 ∧ side b (c.pt y) ∧ dist (c.pt y) p ≤ h) := by
    filter_upwards [geom, hr, hv, hp, point] with i g hr hv hp pt
    rcases eq_or_lt_of_le hr.1 with e0|rp
    · unfold y
      rw [← e0, zero_smul, add_zero, norm_tx, norm_zero, chart0, e, Prod.mk.eta, dist_self]
      exact ⟨max_le (by norm_num) (hx.trans (by norm_num)), pt, hp.le⟩
    obtain ⟨inB, u⟩ := g v hv r ⟨rp, hr.2⟩
    unfold y
    rw [txw, norm_tx, norm_zero, chart0, Prod.dist_eq]
    rw [e] at u
    exact ⟨max_le (by norm_num) ((dist_zero_right _).symm.trans_le inB), half_side _ u,
      max_le ((dist_self _).trans_le hp.le) u.2⟩
  exact ((Budget.Bound.refl _).mul (wh.pow n)).trans
    (high c y hy.left hy.right.left hy.right.right)

/-- Transfer the estimate from a nearby time. -/
theorem pullback
    (point : Ev (side b p)) (hs : Ev (h ≤ 1))
    (smooth : Ev (Cm ESU ∞ f)) (high : EdgeJet B A b p h 1 f)
    {t : Hy ℝ} (ht : Ev (|t - p.1| ≤ h))
    (sample : ‖f (t, p.2)‖ ≲[B] A) :
    ‖f p‖ ≲[B] A := by
  obtain ⟨s, e⟩ := ev_exists.mp (.of_forall (SPatch.cover p.2))
  obtain ⟨x, hx⟩ := ev_exists.mp e
  let c : Hy Patch := ⟨s, p.1⟩
  let w : Hy (V 4) := tx ((t-p.1)/8) 0
  have line : Ev (∀ r : ℝ, tx 0 x + r • w = tx (r*((t-p.1)/8)) x ∧
      c.pt (tx 0 x + r • w) = (p.1 + 8*(r*((t-p.1)/8)), p.2)) := by
    filter_upwards [hx] with i hx r
    rw [← tx_smul, ← tx_add, smul_zero, add_zero, zero_add, chart]
    exact ⟨rfl, Prod.ext rfl hx.2⟩
  have e0 : Ev (c.pt (tx 0 x) = p) :=
    line.mono fun e => by simpa only [zero_smul, add_zero, zero_mul, mul_zero] using (e 0).2
  refine (Budget.Bound.of_ev_eq (e0.mono fun e => congrArg (fun q => ‖f q‖) e.symm)).trans
    (extrap (f := fun z => f (c.pt z)) (w := w) 1
      (smooth.mono fun g => contDiff_iff_contDiffAt.mpr fun _ => (c.cmAt_pt le_rfl).mp g.cmAt)
      ?_ ?_)
  · intro k hk
    obtain rfl := le_antisymm hk.2 hk.1
    refine (Budget.Bound.of_ev_eq ?_).trans sample
    filter_upwards [line] with i g
    rw [Nat.cast_one, (g 1).2, show p.1 + 8 * (1*((t-p.1)/8)) = t from by ring]
  intro r hr
  have wh : ‖w‖ ≲[B] h := by
    simp only [w, norm_tx, norm_zero, Real.norm_eq_abs]
    apply Budget.Bound.of_le (.of_forall (le_max_right ..))
    filter_upwards [ht] with i ht
    price [ht]
  let y : Hy (V 4) := tx 0 x + r • w
  have hy : Ev (‖y‖ ≤ 25/64 ∧ side b (c.pt y) ∧ dist (c.pt y) p ≤ h) := by
    filter_upwards [hr, ht, hs, hx, line, point] with i hr ht hs hx g pt
    unfold y
    rw [(g r).2, Prod.dist_eq, (g r).1, norm_tx, Real.norm_eq_abs]
    rw [Nat.cast_one, mem_Icc] at hr
    refine ⟨by price [hr, ht, hs, hx.1], pt, ?_⟩
    dsimp
    rw [Real.dist_eq, dist_self]
    price [hr, ht]
  exact ((Budget.Bound.refl _).mul (wh.pow 1)).trans
    (high c y hy.left hy.right.left hy.right.right)

section Time

def front (t h : ℝ) := Icc t (t+h)

omit [LocalGeoAPI] in
theorem front_vol {t h : ℝ} (hp : 0 ≤ h) :
    (volume.restrict (front t h)).real univ = h := by
  rw [front, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
    add_sub_cancel_left, ENNReal.toReal_ofReal hp]

omit [LocalGeoAPI] [NormedSpace ℝ E] in
theorem time_pick (hp : Ev (0 < h)) {t : Hy ℝ} {g : Hy (ℝ → E)}
    (hg : g ≲g[B, L2 (volume.restrict (front t h))] A)
    {P : Hy (ℝ → Prop)}
    (hP : Ev (∀ᵐ x ∂(volume.restrict (front t h)), P x)) :
    ∃ x : Hy ℝ, Ev (|x-t| ≤ h) ∧ Ev (P x) ∧ ‖g x‖ * √h ≲[B] A := by
  have e := hp.mono fun p => front_vol (t := t) p.le
  obtain ⟨x, m, g⟩ := pick hg
    (.of_forall (by intro; unfold front; infer_instance))
    ((hp.and e).mono fun q => q.1.trans_eq q.2.symm)
    (hP.mono fun p => (ae_restrict_mem (s := front t h) measurableSet_Icc).and p)
  refine ⟨x, m.left.mono (fun m => ?_), m.right, ?_⟩
  · price [m.1, m.2]
  · price [g, e]

def sector (b : Bool) (p : ESU) (h : ℝ) :=
  front p.1 h ×ˢ half b p.2 h

omit [LocalGeoAPI] in
theorem sector_mem (b p h) :
    ∀ᵐ q ∂(volESU.restrict (sector b p h)), q ∈ sector b p h :=
  ae_restrict_mem (measurableSet_Icc.prod (mhalf ..))

omit [LocalGeoAPI] in
theorem sector_dist {p q : ESU} {h : ℝ} (m : q ∈ sector b p h) :
    dist q p ≤ h := by
  rw [Prod.dist_eq, Real.dist_eq]
  exact max_le (by price [m.1.1, m.1.2]) m.2.2

/-- First-order spacetime estimate. -/
theorem drill4
    (point : Ev (side b p)) (hp : Ev (0 < h)) (hs : Ev (h ≤ 1))
    (smooth : Ev (Cm ESU ∞ f))
    (high : EdgeJet B A b p (2*h) 1 f)
    (field : f ≲g[B, L2 (volESU.restrict (sector b p h))] h^2 * A) :
    ‖f p‖ ≲[B] A := by
  have jet {q : Hy ESU} (hq : Ev (dist q p ≤ h)) : EdgeJet B A b q h 1 f := by
    intro s y n z d
    have l := high s y n z ((hq.and d).mono fun g =>
      (dist_triangle _ q _).trans (by price [g.1, g.2]))
    simp only [pow_one] at l ⊢
    ugrow [l]
  simp only [sector, volESU, ← Measure.prod_restrict] at field
  obtain ⟨e, g, m⟩ := field.lslice (.of_forall inferInstance) (.of_forall inferInstance)
  obtain ⟨t, ht, a, k⟩ := time_pick hp g m
  have d : Ev (dist (t, p.2) p ≤ h) := ht.mono fun g => by
    rw [Prod.dist_eq]
    exact max_le g ((dist_self _).trans_le ((abs_nonneg _).trans g))
  apply pullback point hs smooth
    (jet (hp.mono fun p => (dist_self _).trans_le p.le)) ht
  exact drill (p := (t, p.2)) point hp hs smooth (jet d) ⟨_, a, by ugrow [k, hp]⟩

end Time

omit [LocalGeoAPI] in
theorem sector_fin (b p h) :
    IsFiniteMeasure (volESU.restrict (sector b p h)) := by
  rw [volESU, sector, front, ← Measure.prod_restrict]
  infer_instance

omit [LocalGeoAPI] in
theorem sector_mass (b) (p : Hy ESU) (hp : Ev (0 < h)) :
    (volESU.restrict (sector b p h)).real univ ≲ h := by
  have e : Ev ((volESU.restrict (sector b p h)).real univ ≤ h * area3.real univ) := by
    filter_upwards [hp] with i hp
    rw [measureReal_def, Measure.restrict_apply_univ, sector, volESU, Measure.prod_prod, front,
      Real.volume_Icc, add_sub_cancel_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hp.le
  have n : Ev (0 ≤ (volESU.restrict (sector b p h)).real univ) :=
    .of_forall measureReal_nonneg
  ugrow [e, n]

end Geometry

abbrev clock (p : ESU) : ℝ := p.1

theorem clock_lip (p q : ESU) : |clock p - clock q| ≤ dist p q :=
  le_max_left (dist p.1 q.1) _

theorem z_lip (p q : ESU) : |ESU.z p - ESU.z q| ≤ dist p q := by
  apply le_trans _ (le_max_right (dist p.1 q.1) (dist p.2 q.2))
  exact dist_le_pi_dist p.2.1 q.2.1 3

variable [Lab] {p : Hy ESU} {b : Bool} {h : Hy ℝ}

theorem fresh [UIdx] {q : ESU} {x r} (m : q.2 ∈ half b x r) :
    air q = sigV b q := by
  have n : 0 < sign b * ESU.z q := m.1
  unfold air doubleState Reflection.doubled
  cases b
  · have s : ¬ 0 ≤ ESU.z q := by
      change 0 < -1 * ESU.z q at n
      price [n]
    rw [ite_eq_right s]
    rfl
  · have s : 0 ≤ ESU.z q := by
      change 0 < 1 * ESU.z q at n
      price [n]
    rw [ite_eq_left s]
    rfl

theorem freshA [UIdx] {q : ESU} {x r} (m : q.2 ∈ half b x r) :
    airA q = sigA b q := by
  rw [airA, sigA, fresh m]

/-- In the booth: safely away from the wall. -/
def Booth [UIdx] (p : ESU) : Prop :=
  |clock p - tick| ≤ 0.1 ∧ 0.2 ≤ |ESU.z p|

theorem booth_spread [UIdx] {p q} (a : Booth p) (d : dist q p ≤ 0.05) :
    q ∈ daySet ∧ 0.1 < |ESU.z q| := by
  refine ⟨⟨show |clock q - tick| ≤ 0.2 from ?_, trivial⟩, ?_⟩
  · price [a.1, d, clock_lip q p]
  · price [a.2, d, z_lip q p]

variable {I : Type} [Fintype I] {u : Hy (CField I)} {f : Hy (ESU → Arr I)}
  {T : State →L[ℝ] Arr I}

private theorem booth_l2 (d : Diffuser u f)
    (price' : toFn u - T ∘ air ≺₀g[coarse, L2 dv] 1)
    (a : Ev (Booth p)) (hp : Ev (0 < h)) (hs : Ev (h ≤ 0.05)) :
    f - T ∘ sigV b ≺₀g[coarse, L2 (volESU.restrict (sector b p h))] 1 := by
  have n := (a.and hs).mono fun g q (hq : q ∈ sector b p h) =>
    booth_spread g.1 ((sector_dist hq).trans g.2)
  have m : f - toFn u ≺₀g[coarse, L2 (volESU.restrict (sector b p h))] 1 := by
    apply (GBound.lboundOn (.of_forall (sector_fin ..)) _ (.of_forall (sector_mem ..))
      (fun q hq => (d.diff ((n.and hq).mono fun g => (g.1 q g.2).2)).little)).trans
    change 1 * √_ ≲[coarse] _
    ugrow [sector_mass b p hp, hp, hs]
  apply (m.ladd (price'.lsubset (n.mono fun n _ h => (n _ h).1))).lcongr
  refine .of_forall ?_
  intro
  filter_upwards [sector_mem b p h] with q hq
  change f q - _ + (_ - T (air q)) = f q - _
  rw [fresh hq.2, sub_add_sub_cancel]
  rfl

theorem ord_big : 10 ^ 8 ≤ ord := by
  unfold ord
  price []

theorem tab_pos : Ev (0 < tab) :=
  pp.mono fun p => pow_pos p _

private theorem booth_window (d : Diffuser u f)
    (price' : toFn u - T ∘ air ≺₀g[coarse, L2 dv] 1)
    (a : Ev (Booth p)) (point : Ev (side b p))
    (hp : Ev (0 < h)) (hs : Ev (h ≤ 0.02)) (hl : 1 ≲[coarse] h) :
    ‖f p - T (sigV b p)‖ ≲[faint] h * (tab + m ^ (-60:ℝ) * pitch) := by
  refine drill4 (f := f - T ∘ sigV b) point hp (by price [hs])
    ((d.smooth.and sig_smooth).mono fun g => g.1.sub ((g.2 b).postcomp T.contDiff)) ?_ ?_
  · intro s y hy z hz
    have daymem := ((a.and hs).and hz).mono fun g =>
      (booth_spread g.1.1 (q := s.pt y) (by price [g.2, g.1.2])).1.1
    have j := ((sig_jet b hy daymem z).of_le (j := 1)
      (.of_forall (by have := ord_big; omega))).map T
    have k := d.jet (s := s) hy 1
    simp only [pow_one] at k
    have g := ((k.mono (B := tab + m ^ (-60:ℝ)*pitch)
      (by ugrow [tab_pos, mp, pp])).sub ((j.mono_budget (Budget.base_le _)).mono
      (by ugrow [tab_pos, mp, pp]))).iter (.of_forall le_rfl)
    exact (g.mul (.refl _)).trans (by ugrow [])
  · obtain ⟨r, g, k⟩ := booth_l2 (b := b) d price' a hp (by price [hs])
    exact ⟨r, g, by ugrow [k, hp, hl, tab_pos, tab_c, mp, pp, fc]⟩

theorem Diffuser.booth (d : Diffuser u f)
    (price' : toFn u - T ∘ air ≺₀g[coarse, L2 dv] 1)
    (a : Ev (Booth p)) (point : Ev (side b p)) :
    ‖f p - T (sigV b p)‖ ≺[coarse] 1 := by
  by_contra q
  let x : Hy ℝ := min 1 ‖f p - T (sigV b p)‖
  have xp : Ev (0 < x) := by unfold x; price [q]
  have xu : Ev (x ≤ 1) := .of_forall (min_le_left ..)
  have xl : 1 ≲[coarse] x := by unfold x; price [q]
  have xs : Ev (x ≤ ‖f p - T (sigV b p)‖) := .of_forall (min_le_right ..)
  let bill : Hy ℝ := tab + m ^ (-60:ℝ) * pitch
  have bp : Ev (0 < bill) := by unfold bill; ugrow [tab_pos, mp, pp]
  have bc : bill ≲[coarse] 1 := by unfold bill; ugrow [tab_c, mc, pc, mp]
  let h : Hy ℝ := m * x / (1+bill)
  have k : ‖f p - T (sigV b p)‖ ≲[faint] h * bill :=
    booth_window d price' a point (h := h) (by unfold h; ugrow [mp, xp, bp])
      (by unfold h; price [mp, bp, xp, xu])
      (by unfold h; ugrow [xl, mc, bp, bc])
  unfold h at k
  apply q
  ugrow [k, xs, xp, mf, bp]

theorem Lit.arrival (l : Lit u)
    (price' : toFn u - T ∘ air ≺₀g[coarse, L2 dv] 1)
    (a : Ev (Booth p)) (point : Ev (side b p)) :
    ‖toFn u p - T (sigV b p)‖ ≺[coarse] 1 := by
  obtain ⟨f, d⟩ := l.shine
  have k := d.diff (p := p) (by price [a.mono fun g => g.2])
  have e : Ev (toFn u p - T (sigV b p) =
      (f p - T (sigV b p)) - (f p - toFn u p)) :=
    .of_forall (by intro; abel)
  vgrow [e, d.booth price' a point, k]

def signal : Hy (ESU → Arr Ix.State) := litV.shine.choose

theorem signal_ok : Diffuser wire signal := litV.shine.choose_spec

theorem signal_diff (a : Ev (Booth p)) (point : Ev (side b p)) :
    ‖signal p - eV (sigV b p)‖ ≺[coarse] 1 :=
  signal_ok.booth air_price a point

theorem wire_diff (a : Ev (Booth p)) (point : Ev (side b p)) :
    ‖toFn wire p - eV (sigV b p)‖ ≺[coarse] 1 :=
  litV.arrival air_price a point

def takeA : State →L[ℝ] Ax :=
  Pack.asCLM {
    toFun := fun v => v.vals.a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem wireA_diff (a : Ev (Booth p)) (point : Ev (side b p)) :
    ‖toFn (projectConn wire) p - eA (sigA b p)‖ ≺[coarse] 1 :=
  litA.arrival (T := eA.comp takeA) airA_price a point

omit [Lab] in
theorem z_rule (p : ESU) : ESU.z p ^ 2 = 1 - rad (S3.xyz p.2) ^ 2 := by
  rw [← p.2.2, dot_Q, rad_sq, S3.xyz, add_sub_cancel_left, sq]
  rfl

theorem hub_z : Ev (|ESU.z hub ^ 2 - 1| ≤ 48 * R^2) := by
  filter_upwards [valid.shape] with i g
  have w : Leak.width hub ≤ 4 * R := g.width
  unfold Leak.width at w
  have l := rad_le (S3.xyz hub.2)
  norm_num only [Nat.cast_ofNat] at l
  rw [z_rule]
  have b : ‖S3.xyz hub.2‖ ≤ 4 * R := by price [w]
  have d : rad (S3.xyz hub.2)^2 ≤ (√3 * (4*R))^2 :=
    pow_le_pow_left₀ (rad_nonneg _) (l.trans (mul_le_mul_of_nonneg_left b (by positivity))) _
  rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow] at d
  price [d]

theorem booth_of_small (hs : Ev (R ≤ 0.01)) (a : Ev (dist p hub ≤ 0.05)) :
    Ev (Booth p) := by
  filter_upwards [hub_z, rp, hs, a] with i hz rp hs a
  have t : |clock p - tick| ≤ 0.05 := (clock_lip p hub).trans a
  unfold Booth
  have l : 0.8 ≤ |ESU.z hub| := by
    have k : 0.8 ^ 2 ≤ ESU.z hub ^ 2 := by
      nlinarith only [(abs_le.mp hz).1, sq_le_sq' (show -0.01 ≤ R by price [rp]) hs]
    rw [← sq_abs (ESU.z hub)] at k
    exact le_of_sq_le_sq k (abs_nonneg _)
  price [t, l, z_lip p hub, a]

/-! ## The spatial RMS readout -/

abbrev pitchfork [UIdx] := R * Λ ^ (-1.003:ℝ)

theorem fork_p : Ev (0 < pitchfork) := by unfold pitchfork; ugrow [rp, lp]
theorem fork_small : pitchfork ≺[faint] R := by unfold pitchfork; ugrow [rp, lp, lf]
theorem fork_s : Ev (pitchfork ≤ 1) := by ugrow [fork_small, rp, rs]
theorem fork_c : pitchfork ≐[coarse] 1 := by unfold pitchfork; ugrow [rc, rp, lc, lp]

private theorem bell : ∃ n : ℕ, m ^ (-60:ℝ) * pitch ^ n * pitchfork ^ n
    ≲[faint] Λ ^ (-100 : ℝ) := by
  have floor : Ev (√N ≤ Λ) := by ugrow [nf, np, lp, valid.floor]
  use c 8
  unfold pitchfork
  price [floor, lam, pp, rp]

private theorem ord_fits (w : Ev (0.01 < R)) :
    tab * pitchfork ^ ord ≲[faint] Λ ^ (-100 : ℝ) := by
  have a : pitch ≲[faint] Λ := by price [lam, w]
  have k : Λ ^ (D+101) * pitchfork ^ ord ≲[faint] Λ ^ (-100 : ℝ) := by
    unfold pitchfork ord
    have l : Ev (1 ≤ Λ) := by ugrow [lp, lf]
    price [l, rs, rp]
  exact ((a.pow (D+101)).mul (.refl _)).trans k

private theorem proxy (near : Ev (dist p hub ≤ 0.02)) (b : Bool) :
    ∃ (j : ℕ) (f : Hy (ESU → Arr Ix.State)) (bill : Hy ℝ),
      bill * pitchfork ^ j ≲[faint] Λ ^ (-100 : ℝ) ∧
      Ev (Cm ESU ∞ f) ∧
      (∀ s : Hy Patch, ∀ y : Hy (V 4), Ev (‖y‖ ≤ 25/64) → Ev (side b (s.pt y)) →
        Ev (dist (s.pt y) p ≤ pitchfork) →
        JetAt faint j bill (fun z => f (s.pt z)) y) ∧
      (∀ q : Hy ESU, Ev (dist q p ≤ pitchfork) → Ev (side b q) →
        ‖f q - eV (sigV b q)‖ ≺[coarse] 1) := by
  have r {q : Hy ESU} (h : Ev (dist q p ≤ pitchfork)) : Ev (dist q hub ≤ 0.05) := by
    price [Ev.of_forall (dist_triangle q p hub), h, near, fork_small, rp, rs]
  rcases ev_or.mp (.of_forall (le_or_gt R 0.01)) with hs|hs
  · obtain ⟨j, g⟩ := bell
    exact ⟨j, signal, _, g, signal_ok.smooth, fun _ _ y _ _ => signal_ok.jet y _,
      fun _ h => signal_diff (booth_of_small hs (r h))⟩
  refine ⟨ord, eV ∘ sigV b, tab, ord_fits hs,
    sig_smooth.mono (fun g => (g b).postcomp eV.contDiff), ?_, ?_⟩
  · exact fun s y hy z h => ((sig_jet b hy ((r h).mono fun g =>
      (clock_lip _ hub).trans (g.trans (by norm_num))) z).map eV).mono_budget
      (Budget.base_le _)
  · intro q _ _
    simp only [Function.comp_apply, sub_self, norm_zero]
    ugrow []

theorem sound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Hy (Arr Ix.State →L[ℝ] E)} (hF : ‖F‖ ≲[faint] 1)
    (point : Ev (side b p)) (near : Ev (dist p hub ≤ 0.02))
    {A : Hy ℝ} (ha : Λ ^ (-100:ℝ) ≲[faint] A)
    (slice : (fun q => F (eV (air (p.1, q)))) ≲g[faint, L2
      (area3.restrict (Metric.closedBall p.2 pitchfork))] pitchfork ^ (1.5:ℝ) * A) :
    ‖F (eV (sigV b p))‖ ≲[faint] A := by
  obtain ⟨j, f, bill, k, sm, jt, ne⟩ := proxy near b
  let low : Hy ℝ := pitchfork ^ (1.5:ℝ) * Λ ^ (-100:ℝ)
  have small : low ≲[faint] A := by unfold low; ugrow [fork_s, fork_p, ha]
  have err (q : Hy ESU) (d : Ev (dist q p ≤ pitchfork)) (z : Ev (side b q)) :
      ‖F (f q) - F (eV (sigV b q))‖ ≲[faint] low := by
    simp only [← map_sub]
    unfold low
    vgrow [ne q d z, hF, fork_c, fork_p, lc, lp, fc]
  suffices ‖F (f p)‖ ≲[faint] A by
    have e := err p (fork_p.mono fun g => (dist_self _).trans_le g.le) point
    have u : ‖F (f p) - (F (f p) - F (eV (sigV b p)))‖ ≲[faint] A := by
      vgrow [e, small, this]
    simpa only [sub_sub_cancel] using u
  refine drill (f := F ∘ f) point fork_p fork_s
    (sm.mono fun g => g.postcomp F.contDiff) (n := j) ?_ ?_
  · intro s y hy z d
    have l := ((JetAt.const hF).clm_apply (jt s y hy z d) (.const _)).iter (.of_forall le_rfl)
    simp only [one_mul] at l
    exact (l.mul (.refl _)).trans (k.trans ha)
  · let μ : Hy (Measure S3) := area3.restrict (half b p.2 pitchfork)
    have g : (fun q => F (f (p.1, q)) - F (eV (air (p.1, q))))
        ≲g[faint, L2 μ] pitchfork ^ (1.5:ℝ) * A := by
      have m : Ev (0 ≤ μ.real univ ∧ μ.real univ ≤ area3.real univ) := by
        unfold μ
        simp only [measureReal_def, Measure.restrict_apply_univ]
        exact .of_forall ⟨ENNReal.toReal_nonneg, measureReal_mono (subset_univ _)⟩
      apply (GBound.lboundOn (r := low) (.of_forall inferInstance)
        _ (.of_forall (ae_restrict_mem (mhalf ..))) ?_).trans
      · change low * √_ ≲[faint] _
        unfold low
        ugrow [m, ha]
      intro q mq
      have e := err (p.1, q) ((mq.and fork_p).mono fun g =>
        max_le ((dist_self _).trans_le g.2.le) g.1.2) (mq.mono fun g => half_side _ g)
      exact (Budget.Bound.of_ev_eq (mq.mono fun g => by rw [fresh g])).trans e
    simpa only [sub_add_cancel, Function.comp_apply] using
      g.ladd (slice.lsubset (.of_forall (fun g => g.2)))

/-! ## Second estimate by the first-order structure -/

def grad (i : Fin 4) : State →L[ℝ] Ax :=
  Pack.asCLM {
    toFun := fun v => v.grad i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem norm_neck [UIdx] (b p) : ‖neck b p‖ = ‖sigA b p‖ := by
  cases b <;> simp [neck, sign]

theorem neck_le (b) (p : Hy ESU) : ‖neck b p‖ ≲ ‖sigV b p‖ := by
  simp only [norm_neck]
  change ‖takeA _‖ ≲ _
  vgrow []

theorem grad_le (b) (p : Hy ESU) (i) : ‖Ederiv i (neck b) p‖ ≲ ‖sigV b p‖ := by
  have e : Ev (Ederiv i (neck b) p =
      sign b • grad i (sigV b p) + driftMap i (neck b p)) :=
    dneck.mono fun g => g b p i
  vgrow [e, neck_le b p]

theorem neck_jet (b) {s : Hy Patch} {y : Hy (V 4)}
    (hy : Ev (‖y‖ ≤ 25/64)) :
    JetAt .base 1 ‖sigV b (s.pt y)‖ (fun z => neck b (s.pt z)) y := by
  refine to_patch (neck_smooth.mono fun g => g b) hy ?_
  rintro (_|⟨i, _|_⟩) hw
  · exact Budget.of_bound _ (neck_le ..)
  · exact Budget.of_bound _ (grad_le ..)
  · simp at hw

abbrev beach [UIdx] := Metric.closedBall hub (0.00009 * R)
abbrev slack [UIdx] := Metric.closedBall hub (0.00007 * R)

theorem slack_beach : Ev (slack ⊆ beach) :=
  rp.mono fun g => Metric.closedBall_subset_closedBall (by price [g])

theorem spot_slack : Ev (car.spot ⊆ slack) :=
  rp.mono fun g => Metric.closedBall_subset_closedBall (by
    change 0.0000015 * R ≤ _
    price [g])

theorem small_dist (a : Ev (p ∈ beach)) : Ev (dist p hub ≤ 0.02) := by
  change Ev (dist p hub ≤ _) at a
  price [a, rs]

theorem beach_day (a : Ev (p ∈ beach)) : Ev (clock p ∈ day) :=
  (small_dist a).mono fun g =>
    (clock_lip _ hub).trans (g.trans (by norm_num))

private theorem swell (a : Ev (p ∈ car.spot)) (hh : h ≺[faint] R) :
    Ev (Metric.closedBall p h ⊆ slack) := by
  have k : Ev (h + dist p hub ≤ 0.00007*R) := by
    change Ev (dist p hub ≤ 0.0000015 * R) at a
    price [a, hh, rp]
  exact k.mono fun k _ d => (dist_triangle _ p hub).trans ((add_le_add_left d _).trans k)

/-- Bound on scaled field over a slightly enlarged spot. -/
def Breezy : Prop :=
  ∀ (b : Bool) (p : Hy ESU), Ev (side b p) → Ev (p ∈ slack) →
    R * ‖sigV b p‖ ≲[faint] Λ ^ (0.007:ℝ)

def WetSand : Prop :=
  eA ∘ airA ≲g[faint, L2 (volESU.restrict beach)] R^2 * Λ ^ (-0.85:ℝ)

theorem recede (wind : Breezy) (wet : WetSand)
    (point : Ev (side b p)) (a : Ev (p ∈ car.spot)) :
    ‖sigA b p‖ ≲[faint] Λ ^ (-0.2:ℝ) := by
  let h : Hy ℝ := R * Λ ^ (-0.25:ℝ)
  have hp : Ev (0 < h) := by unfold h; ugrow [rp, lp]
  have hs : h ≺[faint] R := by unfold h; ugrow [rp, lp, lf]
  simp only [← norm_neck]
  refine drill4 point hp (by ugrow [hs, rp, rs]) (neck_smooth.mono fun g => g b) ?_ ?_
  · intro s y hy z d
    have g := wind b _ z ((d.and (swell a (h := 2*h) (by ugrow [hs]))).mono fun g => g.2 g.1)
    have jt := (neck_jet (s := s) b hy).iter (.of_forall le_rfl)
    simp only [pow_one]
    unfold h
    ugrow [jt, g, rp, lp, lf]
  · have sub : Ev (sector b p h ⊆ beach) :=
      ((swell a hs).and slack_beach).mono fun g _ m => g.2 (g.1 (sector_dist m))
    unfold WetSand at wet
    apply ((wet.lsubset sub).ldomOn _ (.of_forall (sector_mem ..)) ?_).trans
    · unfold h
      ugrow [rp, lp, lf]
    intro q mq
    simp only [norm_neck, Function.comp_apply]
    have e : Ev (sigA b q = rA (eA (airA q))) :=
      mq.mono fun g => by rw [readA, freshA g.2]
    vgrow [e]

/-! ## Filling in exceptional times -/

private theorem pick_breeze
    {e : Hy (ℝ → ℝ)} (err : e ≺₀g[coarse, L2 volume] 1)
    {P : Hy (ℝ → Prop)} (good : Ev (∀ᵐ t, P t))
    (hp : Ev (0 < h)) (hl : 1 ≲[coarse] h)
    (t : Hy ℝ) :
    ∃ x : Hy ℝ, Ev (|x-t| ≤ h) ∧ Ev (P x) ∧ e x ≺[coarse] 1 := by
  obtain ⟨r, a, l⟩ := err
  have g : e ≲g[faint, L2 volume] r := ⟨_, a, .rfl⟩
  obtain ⟨x, d, p, v⟩ := time_pick (t := t) hp g.lrestrict
    (good.mono fun g => ae_restrict_of_ae g)
  exact ⟨x, d, p, by ugrow [v, hp, hl, l, fc]⟩

theorem fill
    {e : Hy (ℝ → ℝ)} (err : e ≺₀g[coarse, L2 volume] 1)
    {P : Hy (ℝ → Prop)} (good : Ev (∀ᵐ t, P t))
    (input : ∀ (b : Bool) (q : Hy ESU), Ev (side b q) → Ev (q ∈ beach) →
      Ev (P (clock q)) → e (clock q) ≺[coarse] 1 →
      R * ‖sigV b q‖ ≲[faint] Λ ^ (0.007:ℝ)) :
    Breezy := by
  intro b p point a
  let h : Hy ℝ := m * R / (1+tab)
  have hp : Ev (0 < h) := by unfold h; ugrow [mp, rp, tab_pos]
  have hs : h ≺[faint] R := by unfold h; ugrow [mf, rp, tab_pos]
  obtain ⟨x, dx, gx, l⟩ := pick_breeze err good hp
    (by unfold h; ugrow [mc, rc, tab_c, tab_pos]) p.1
  have around (q : Hy ESU) (d : Ev (dist q p ≤ h)) : Ev (q ∈ beach) := by
    change Ev (dist q hub ≤ _)
    change Ev (dist p hub ≤ _) at a
    price [Ev.of_forall (dist_triangle q p hub), d, a, hs, rp]
  have sample := input b (x, p.2) point (around _ (dx.mono fun d =>
    max_le d ((dist_self _).trans_le ((abs_nonneg _).trans d)))) gx l
  suffices ‖sigV b p‖ ≲[faint] Λ ^ (0.007:ℝ) / R by ugrow [this, rp]
  refine pullback point (by ugrow [hs, rp, rs]) (sig_smooth.mono fun g => g b) ?_ dx
    (by ugrow [sample, rp])
  intro s y hy z d
  have jt := (sig_jet b hy (beach_day (around _ d)) z).iter (j := 1)
    (.of_forall (by have := ord_big; omega))
  simp only [pow_one]
  unfold h
  ugrow [jt, mf, rp, rs, tab_pos, lp, lf]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.QP
