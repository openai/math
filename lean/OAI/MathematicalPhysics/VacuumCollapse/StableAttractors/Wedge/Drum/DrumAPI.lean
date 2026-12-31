module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Elementary wedge geometry

Drum coordinates, dips, basic inclusions and agreement of domains
(e.g., `edge_graph` for morphs, using cove room).
Closedness and cone specialization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum

set_option autoImplicit false
open scoped Accelerate

public section

noncomputable section

open scoped Price

open Cyl Set Filter Topology

section Basic
variable (D : Drum) (τ τc u : ℝ) (a : X 2) (p : X 4)

/-! ## Coordinates -/

@[simp] theorem time_pt : D.pt τ u a 0 = τ := /-impl-/ X.cons_zero ..

@[simp] theorem rel_pt : D.rel (D.pt τ u a) = X.cons u a := /-impl-/ by
  simp [pt, rel]

@[simp] theorem v_pt : D.v (D.pt τ u a) = u := /-impl-/ by simp [v]

@[simp] theorem θ_pt : D.θ (D.pt τ u a) = a := /-impl-/ by simp [θ]

@[simp] theorem ρ_pt : D.ρ (D.pt τ u a) = rho D.b a := /-impl-/ by simp [ρ]

@[simp] theorem pt_proj : D.pt (p 0) (D.v p) (D.θ p) = p := /-impl-/ by
  simp only [pt, v, θ, rel, X.cons_tail, add_sub_cancel]

@[simp] theorem pt_zero : D.pt τ 0 0 = D.axis τ := /-impl-/ by simp [pt, axis]

@[simp] theorem time_axis : D.axis τ 0 = τ := /-impl-/ X.cons_zero ..

@[simp] theorem rel_axis : D.rel (D.axis τ) = 0 := /-impl-/ by simp [axis, rel]

@[simp] theorem v_axis : D.v (D.axis τ) = 0 := /-impl-/ by simp [v]

@[simp] theorem θ_axis : D.θ (D.axis τ) = 0 := /-impl-/ by simp [θ]

theorem norm_rel : ‖D.rel p‖ = max |D.v p| ‖D.θ p‖ := /-impl-/ by
  rw [← X.cons_tail (D.rel p), X.norm_cons]; rfl

theorem rel_v : |D.v p| ≤ ‖D.rel p‖ := /-impl-/ by rw [norm_rel]; exact le_max_left ..

theorem rel_θ : ‖D.θ p‖ ≤ ‖D.rel p‖ := /-impl-/ by rw [norm_rel]; exact le_max_right ..

theorem isOpen_punct : IsOpen D.punct := /-impl-/
  isOpen_ne_fun (by fun_prop) continuous_const

theorem ρ_def : D.ρ p = rho D.b (D.θ p) := rfl

@[simp] theorem ρ_axis : D.ρ (D.axis τ) = 0 := /-impl-/ by simp [ρ]

@[simp] theorem hi_zero : D.hi 0 = 0 := /-impl-/ barrier_zero _

@[simp] theorem lo_zero : D.lo 0 = 0 := /-impl-/ barrier_zero _

@[simp] theorem graph_zero (χ : ℝ → ℝ) (d : ℝ) : D.graph χ d 0 = 0 := /-impl-/
  barrier_zero _

/-! ## Dips -/

variable {r d e : ℝ} {χ : ℝ → ℝ}

theorem step_zero (h : r ≤ 1) : step r = 0 := /-impl-/
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem step_one (h : 2 ≤ r) : step r = 1 := /-impl-/
  Real.smoothTransition.one_of_one_le (by price)

theorem monotone_step : Monotone step := /-impl-/
  fun _ _ h => Real.smoothTransition.monotone (by gcongr)

-- begin internal

private theorem step_reg : ContDiff ℝ 1 step := by unfold step; fun_prop

private theorem step_slope (r : ℝ) : |r * deriv step r| ≤ steep/2 := by
  let f := fun r => |r * deriv step r|
  have c : Continuous f := (continuous_id'.mul (step_reg.continuous_deriv le_rfl)).abs
  have k : HasCompactSupport f := by
    refine .intro (K := Icc 1 2) isCompact_Icc fun x hx => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · have e := (gt_mem_nhds h).mono fun _ h => step_zero (le_of_lt h)
      simp [f, EventuallyEq.deriv_eq e]
    · have e := (lt_mem_nhds h).mono fun _ h => step_one (le_of_lt h)
      simp [f, EventuallyEq.deriv_eq e]
  change f r ≤ (100 + 4 * (⨆ x, f x)) / 2
  have n : 0 ≤ f r := abs_nonneg _
  price +defeq [le_ciSup (c.bddAbove_range_of_hasCompactSupport k) r]

-- end internal

theorem dip_step : Dip step := /-impl-/
  ⟨fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun _ h => step_one (by price), step_reg,
    fun r => by price [step_slope r]⟩

theorem notch_small (h : r ≤ 1/4) : notch r = 1 := /-impl-/ by
  rw [notch, step_zero (by price), step_zero (by price)]; ring

theorem notch_large (h : 4 ≤ r) : notch r = 1 := /-impl-/ by
  rw [notch, step_one (by price), step_one (by price)]; ring

theorem notch_zero (h : r ∈ Icc (1/2) 2) : notch r = 0 := /-impl-/ by
  rcases h with ⟨_, _⟩; rw [notch, step_one (by price), step_zero (by price)]; ring

theorem dip_notch : Dip notch := /-impl-/ by
  refine ⟨fun r => ?_, fun _ h => notch_large (by price), ?_, fun r => ?_⟩
  · rcases le_total r 1 with h | h
    · rw [notch, step_zero (r := r/2) (by price), add_zero]
      have v := dip_step.vals (4*r)
      exact ⟨sub_nonneg.mpr v.2, sub_le_self _ v.1⟩
    · rw [notch, step_one (by price), sub_self, zero_add]
      exact dip_step.vals _
  · unfold notch; have := step_reg; fun_prop
  · have h := fun x => (step_reg.differentiable one_ne_zero x).hasDerivAt
    have h₁ := (h _).comp r ((hasDerivAt_id' r).const_mul 4)
    have h₂ := (h _).comp r ((hasDerivAt_id' r).div_const 2)
    rw [(show HasDerivAt notch _ r from (h₁.const_sub 1).add h₂).deriv]
    price +defeq only [step_slope (4*r), step_slope (r/2)]

theorem graph_step_lo (hd : 0 < d) (ha : rho D.b a ≤ d) :
    D.graph step d a = D.lo a := /-impl-/ by
  simp [graph, lo, step_zero ((div_le_one hd).mpr ha)]

theorem graph_step_hi (hd : 0 < d) (ha : 2*d ≤ rho D.b a) :
    D.graph step d a = D.hi a := /-impl-/ by
  simp [graph, hi, step_one ((le_div_iff₀ hd).mpr ha)]

theorem graph_far (hχ : Dip χ) (hd : 0 < d) (ha : 8*d ≤ rho D.b a) :
    D.graph χ d a = D.hi a := /-impl-/ by
  simp [graph, hi, hχ.far _ ((le_div_iff₀ hd).mpr ha)]

/-! ## Trivial inclusions -/

theorem wedge_subset_full : D.wedge ⊆ D.full := fun _ hp => hp.1

@[simp] theorem raise_zero : D.raise 0 = D.wedge := /-impl-/ by
  simp [raise, wedge]

theorem raise_mono (h : d ≤ e) : D.raise d ⊆ D.raise e := /-impl-/
  fun _ hp => ⟨hp.1, fun h' => (hp.2 h').trans (add_le_add le_rfl h)⟩

theorem band_mono (h : d ≤ e) : D.band d ⊆ D.band e := /-impl-/
  fun _ hp => ⟨hp.1.trans h, hp.2⟩

theorem wedge_echo {L : ℝ} (h : Periodic D.r L) :
    p + X.cons L 0 ∈ D.wedge ↔ p ∈ D.wedge := /-impl-/ by
  simp [wedge, below, full, rel, v, θ, h p, tube, rad]

theorem drumSet_cut : D.DrumSet (D.cut τc) := .morph _ dip_step _

end Basic

variable {D : Drum}

theorem rel_reg (D : Drum) : ContDiff ℝ 1 D.rel := /-impl-/ by unfold rel; fun_prop
theorem v_reg (D : Drum) : ContDiff ℝ 1 D.v := /-impl-/ by unfold v rel; fun_prop
theorem θ_reg (D : Drum) : ContDiff ℝ 1 D.θ := /-impl-/ by unfold θ rel; fun_prop

theorem moving_reg (D : Drum) (τc : ℝ) : ContDiff ℝ 1 (D.moving τc) := /-impl-/ by
  unfold moving depth; have := step_reg; fun_prop

theorem graph_eq (D : Drum) (χ : ℝ → ℝ) (d : ℝ) (a : X 2) :
    D.graph χ d a = D.lo a + rho D.b a * χ (rho D.b a / d) * (D.upper - D.lower) := /-impl-/ by
  unfold graph lo barrier; ring

theorem small_len {n} (hn : n ≤ 4) {x : X n} (h : ‖x‖ ≤ 0.05) : len x ≤ 0.1 := /-impl-/ by
  exact (len_le_double x hn).trans (by price)

-- begin internal

private theorem mem_cut {p : X 4} {τc : ℝ} :
    p ∈ D.cut τc ↔ p ∈ D.cutAt (D.moving τc (p 0)) := by
  simp only [cut, morph, cutAt, below, mem_ofPred]

-- end internal

theorem rad_lt_of_near_focus {p : X 4} (h : ‖X.tail p - focus‖ ≤ 0.05) :
    rad p < 0.4 := /-impl-/ by
  price [rad_sub_focus p]

theorem rad_focus_lt_one (t : ℝ) : rad (X.cons t focus) < 1 := /-impl-/
  (rad_lt_of_near_focus (by norm_num)).trans (by norm_num)

theorem rel_tube (hc : D.o = focus) {p : X 4} (hp : ‖D.rel p‖ ≤ 0.01) :
    p ∈ tube 0.4 := /-impl-/ by
  rw [rel, hc] at hp
  exact (rad_lt_of_near_focus (hp.trans (by norm_num))).le

theorem inactive (D : Drum) {p : X 4} {g : ℝ → X 2 → ℝ}
    (hc : Continuous (fun x : X 4 => g (x 0) (D.θ x)))
    (hv : ‖D.rel p‖ ≤ D.patch → D.v p < g (p 0) (D.θ p)) :
    D.below g =ᶠ[𝓝 p] D.full := /-impl-/ by
  rcases le_or_gt ‖D.rel p‖ D.patch with hr | hr
  · filter_upwards [((isOpen_lt D.v_reg.continuous hc).mem_nhds (hv hr))] with q hq
    exact propext ⟨fun h => h.1, fun h => ⟨h, fun _ => le_of_lt hq⟩⟩
  · filter_upwards [D.rel_reg.continuous.norm.continuousAt.eventually (lt_mem_nhds hr)] with q hq
    exact propext ⟨fun h => h.1, fun h => ⟨h, fun hn => (hq.asymm hn).elim⟩⟩

namespace Sound

variable (h : D.Sound) {d e : ℝ} {χ : ℝ → ℝ}
include h

-- begin internal

private theorem wt : Weights D.b := h.weights

-- end internal

theorem ρ_nonneg (p : X 4) : 0 ≤ D.ρ p := /-impl-/ h.wt.rho_nonneg _

theorem ρ_pos {p : X 4} : 0 < D.ρ p ↔ D.θ p ≠ 0 := /-impl-/ h.wt.rho_pos

theorem ρ_hit {p : X 4} {w : ℝ} (hp : p ∈ D.punct) (v : D.v p = barrier D.b w (D.θ p)) :
    0 < D.ρ p := /-impl-/ by
  refine h.ρ_pos.mpr (fun t => hp ?_)
  have eq := D.pt_proj p
  rw [v, t, barrier_zero, pt_zero] at eq
  rw [← eq, axis, X.tail_cons]

theorem ρ_reg : ContDiff ℝ 1 D.ρ := /-impl-/ h.wt.rho_reg.comp D.θ_reg

theorem hi_reg : ContDiff ℝ 1 D.hi := /-impl-/ h.wt.barrier_reg _

theorem lo_reg : ContDiff ℝ 1 D.lo := /-impl-/ h.wt.barrier_reg _

theorem patch_ρ {a : X 2} (ha : ‖a‖ ≤ D.patch) : rho D.b a < 1 := /-impl-/ by
  have s := h.patch_small
  exact (h.wt.rho_le_norm (by price)).trans_lt (by price)

theorem width_pos : 0 < D.upper - D.lower := /-impl-/ by price [h.upper, h.lower]

theorem lo_le_hi (a : X 2) : D.lo a ≤ D.hi a := /-impl-/
  h.wt.barrier_mono _ (sub_pos.mp h.width_pos).le

theorem hi_nonneg {a : X 2} (ha : rho D.b a ≤ 1) : 0 ≤ D.hi a := /-impl-/ by
  simpa [hi] using h.wt.mul_le_barrier ha (sub_nonneg.mpr h.upper.le)

theorem width_mem (hχ : Dip χ) (r : ℝ) :
    D.lower + χ r * (D.upper-D.lower) ∈ Icc D.lower D.upper := /-impl-/ by
  have hle := (sub_pos.mp h.width_pos).le
  exact (convex_Icc _ _).add_smul_sub_mem ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ (hχ.vals _)

theorem graph_mem (hχ : Dip χ) (d : ℝ) (a : X 2) :
    D.graph χ d a ∈ Icc (D.lo a) (D.hi a) := /-impl-/
  ⟨h.wt.barrier_mono _ (h.width_mem hχ _).1, h.wt.barrier_mono _ (h.width_mem hχ _).2⟩

theorem moving_mem (τc τ : ℝ) : D.moving τc τ ∈ Ioc 0 (2*D.tail) := /-impl-/ by
  have hd := depth_pos D.b τc τ
  simp only [moving]
  rcases le_total (2*D.tail) (depth D.b τc τ) with q | q
  · rw [step_one ((le_div_iff₀ h.tail_pos).mpr q), one_mul, add_sub_cancel]
    exact ⟨by price [h.tail_pos], le_rfl⟩
  · exact (convex_Ioc _ _).add_smul_sub_mem ⟨hd, q⟩ ⟨hd.trans_le q, le_rfl⟩ (dip_step.vals _)

theorem moving_eq {τc τ : ℝ} (ht : depth D.b τc τ ≤ D.tail) :
    D.moving τc τ = depth D.b τc τ := /-impl-/ by
  simp [moving, step_zero ((div_le_one h.tail_pos).mpr ht)]

theorem graph_reg (hχ : Dip χ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hp : ∀ t, 0 < f t) :
    ContDiff ℝ 1 (fun p : X 4 => D.graph χ (f (p 0)) (D.θ p)) := /-impl-/ by
  simp only [graph_eq, ← ρ_def]
  have := hχ.reg; have := D.θ_reg; have := h.lo_reg; have := h.ρ_reg
  fun_prop (disch := exact fun _ => (hp _).ne')

theorem graph_moving_reg (hχ : Dip χ) (τc : ℝ) :
    ContDiff ℝ 1 (fun p : X 4 => D.graph χ (D.moving τc (p 0)) (D.θ p)) := /-impl-/
  h.graph_reg hχ (D.moving_reg τc) (fun t => (h.moving_mem τc t).1)

/-! ## Inclusions -/

theorem morph_subset_wedge (hχ : Dip χ) (τc : ℝ) :
    D.morph χ τc ⊆ D.wedge := /-impl-/
  fun _ hp => ⟨hp.1, fun hn => (hp.2 hn).trans (h.graph_mem hχ _ _).2⟩

theorem cutAt_subset_wedge (d : ℝ) : D.cutAt d ⊆ D.wedge := /-impl-/
  fun _ hp => ⟨hp.1, fun hn => (hp.2 hn).trans (h.graph_mem dip_step _ _).2⟩

theorem cutAt_antitone (hd : 0 < d) (he : d ≤ e) :
    D.cutAt e ⊆ D.cutAt d := /-impl-/ by
  intro p hp
  refine ⟨hp.1, fun hn => (hp.2 hn).trans (h.wt.barrier_mono _ ?_)⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (monotone_step (div_le_div_of_nonneg_left (h.ρ_nonneg _) hd he)) h.width_pos.le)

theorem core_subset_cut (τc : ℝ) : D.core ⊆ D.cut τc := /-impl-/ by
  intro p hp
  have m := h.moving_mem τc (p 0)
  exact mem_cut.mpr (h.cutAt_antitone m.1 m.2 hp)

theorem core_subset_wedge : D.core ⊆ D.wedge := /-impl-/ h.cutAt_subset_wedge _

theorem cut_subset_wedge (τc : ℝ) : D.cut τc ⊆ D.wedge := /-impl-/
  h.morph_subset_wedge dip_step _

-- begin internal

private theorem diff {p : X 4} (hp : p ∈ D.wedge) (hn : p ∉ D.cutAt d) (hd : 0 < d) :
    p ∈ D.band (2*d) ∧ D.lo (D.θ p) < D.v p := by
  have hn' : ¬ (‖D.rel p‖ < D.patch → D.v p ≤ D.graph step d (D.θ p)) :=
    fun h => hn ⟨hp.1, h⟩
  push Not at hn'
  have hi := hp.2 hn'.1
  have lo := (h.graph_mem dip_step d (D.θ p)).1.trans_lt hn'.2
  refine ⟨⟨?_, lo.le, hi⟩, lo⟩
  by_contra! e
  rw [D.graph_step_hi _ hd e.le] at hn'
  exact hi.not_gt hn'.2

-- end internal

theorem wedge_diff_cut {τc : ℝ} {p : X 4} (hp : p ∈ D.wedge) (hn : p ∉ D.cut τc) :
    p ∈ D.band (2 * D.moving τc (p 0)) ∧ D.lo (D.θ p) < D.v p := /-impl-/
  h.diff hp (mt mem_cut.mpr hn) (h.moving_mem _ _).1

theorem wedge_diff_core {p : X 4} (hp : p ∈ D.wedge) (hn : p ∉ D.core) :
    p ∈ D.band (4 * D.tail) ∧ D.lo (D.θ p) < D.v p := /-impl-/ by
  rw [show 4*D.tail = 2*(2*D.tail) by ring]; exact h.diff hp hn (by price [h.tail_pos])

theorem cove_mono (he : d ≤ e) : D.cove d ⊆ D.cove e := /-impl-/
  fun _ hp => ⟨hp.1.trans he, hp.2.trans (mul_le_mul_of_nonneg_left he
    (by price [h.width_pos]))⟩

theorem ρ_le_rel {p : X 4} (hp : ‖D.rel p‖ ≤ 0.25) : D.ρ p ≤ ‖D.rel p‖ := /-impl-/
  (h.wt.rho_le_norm ((D.rel_θ p).trans hp)).trans (D.rel_θ p)

theorem mem_cove {p : X 4} {r : ℝ} (hp : ‖D.rel p‖ ≤ 0.25) (hr : ‖D.rel p‖ ≤ r) :
    p ∈ D.cove r := /-impl-/
  ⟨(h.ρ_le_rel hp).trans hr, ((D.rel_v p).trans hr).trans
    (le_mul_of_one_le_left ((norm_nonneg _).trans hr) (by price only [h.width_pos]))⟩

theorem cove_ball {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ x : X 4, ‖D.rel x‖ ≤ δ → x ∈ interior (D.cove r) := /-impl-/ by
  refine ⟨min r 0.25 / 2, by positivity, fun x hx => mem_interior_iff_mem_nhds.mpr ?_⟩
  have lt : ‖D.rel x‖ < min r 0.25 := hx.trans_lt (half_lt_self (by positivity))
  exact (D.rel_reg.continuous.norm.continuousAt.eventually (ge_mem_nhds lt)).mono
    fun _ y => h.mem_cove (le_min_iff.mp y).2 (le_min_iff.mp y).1

theorem axis_interior_cove (t : ℝ) {r : ℝ} (hr : 0 < r) :
    D.axis t ∈ interior (D.cove r) := /-impl-/ by
  obtain ⟨δ, p, m⟩ := h.cove_ball hr
  exact m _ (by simpa using p.le)

theorem cove_focus {r : ℝ} (hr : 0 < r) {ι : Type*} {l : Filter ι} {x : ι → X 4}
    (hx : Tendsto (fun i => X.tail (x i)) l (𝓝 focus)) :
    ∀ᶠ i in l, x i ∈ interior (D.cove r) := /-impl-/ by
  obtain ⟨δ, p, m⟩ := h.cove_ball hr
  rw [← h.center] at hx
  exact (hx.eventually (Metric.closedBall_mem_nhds _ p)).mono fun i hi =>
    m _ (by rwa [rel, ← dist_eq_norm])

theorem band_subset_cove (hd : d ≤ 1) : D.band d ⊆ D.cove d := /-impl-/ by
  rintro p ⟨hr, lo, hi⟩
  refine h.cove_mono hr ⟨le_rfl, ?_⟩
  rw [abs_le, ← neg_mul]
  refine ⟨le_trans ?_ lo, hi.trans ?_⟩
  · exact h.wt.mul_le_barrier (hr.trans hd) (by price only [h.upper])
  · exact h.wt.barrier_le_mul _ (by price only [h.lower])

theorem patch_tube {p : X 4} (hp : ‖D.rel p‖ ≤ D.patch) :
    p ∈ tube 0.4 := /-impl-/ rel_tube h.center (hp.trans h.patch_small.le)

theorem tube_nhds {p : X 4} (hp : p ∈ D.full) : tube 1 ∈ 𝓝 p := /-impl-/ by
  rw [← mem_interior_iff_mem_nhds, tube_interior]
  exact (tube_mem.mp (h.bounded hp)).trans_lt (by norm_num)

theorem cove_rel {p : X 4} (hp : p ∈ D.cove (20*D.tail)) :
    ‖D.rel p‖ < D.patch := /-impl-/ by price [(h.room p hp).1, h.patch_pos]

theorem mem_interior_full {p : X 4} (hp : p ∈ D.full) (hr : D.r p < 0) :
    p ∈ interior D.full := /-impl-/
  mem_interior_iff_mem_nhds.mpr (inter_mem (h.tube_nhds hp) ((h.reg p hp.1).continuousAt.eventually
    (ge_mem_nhds hr)))

theorem cove_full {p : X 4} (hp : p ∈ D.cove (20*D.tail)) : p ∈ interior D.full := /-impl-/
  h.mem_interior_full ⟨tube_mem.mpr ((tube_mem.mp (h.patch_tube
    (h.cove_rel hp).le)).trans (by norm_num)), (h.room p hp).2.le⟩ (h.room p hp).2

theorem wedge_on_cove {p : X 4} (hp : p ∈ D.cove (20*D.tail)) :
    p ∈ D.wedge ↔ D.v p ≤ D.hi (D.θ p) := /-impl-/
  ⟨fun hw => hw.2 (h.cove_rel hp), fun hw => ⟨interior_subset (h.cove_full hp), fun _ => hw⟩⟩

theorem core_on_cove {p : X 4} (hp : p ∈ D.cove (2*D.tail)) :
    p ∈ D.core ↔ D.v p ≤ D.lo (D.θ p) := /-impl-/ by
  have hp' := h.cove_mono (e := 20*D.tail) (by price [h.tail_pos]) hp
  simp [core, cutAt, below, interior_subset (h.cove_full hp'), h.cove_rel hp',
    D.graph_step_lo _ (by price [h.tail_pos]) hp.1]

theorem band_subset_wedge (hd : d ≤ 20*D.tail) : D.band d ⊆ D.wedge := /-impl-/
  fun _ hp => (h.wedge_on_cove (h.cove_mono hd (h.band_subset_cove
    (by price [h.tail_small]) hp))).mpr hp.2.2

/-- Even the dipped graphs are inactive on the outer half of the patch. -/
theorem edge_graph (hχ : Dip χ) (hd : d ∈ Ioc 0 (2*D.tail)) {p : X 4} (hp : p ∈ D.full)
    (he : ‖D.rel p‖ ∈ Icc (D.patch/2) D.patch) : D.v p < D.graph χ d (D.θ p) := /-impl-/ by
  have hv := h.edge p hp he
  by_cases hr : 8*d ≤ D.ρ p
  · rwa [D.graph_far _ hχ hd.1 hr]
  by_contra! hn
  have hb : p ∈ D.band (20*D.tail) := ⟨by price only [hr, hd.2, h.tail_pos],
    (h.graph_mem hχ d _).1.trans hn, hv.le⟩
  have hc := h.band_subset_cove (by price only [h.tail_small]) hb
  price only [(h.room p hc).1, he.1, h.patch_pos]

theorem wedge_inactive {p : X 4} (hp : p ∈ D.full)
    (hv : ‖D.rel p‖ < D.patch → D.v p < D.hi (D.θ p)) :
    D.wedge =ᶠ[𝓝 p] D.full := /-impl-/ by
  apply D.inactive (h.hi_reg.continuous.comp D.θ_reg.continuous)
  intro hr
  rcases hr.lt_or_eq with hr | hr
  · exact hv hr
  · exact h.edge p hp ⟨by price [h.patch_pos], hr.le⟩

theorem mem_interior_wedge {p : X 4} (hp : p ∈ interior D.full)
    (hv : ‖D.rel p‖ < D.patch → D.v p < D.hi (D.θ p)) :
    p ∈ interior D.wedge := /-impl-/ by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(h.wedge_inactive (interior_subset hp) hv).mem_iff,
    mem_interior_iff_mem_nhds.mp hp] with q hq using hq.mpr

/-! ## Domain regularity -/

theorem isClosed_full : IsClosed D.full := /-impl-/
  (tube_closed _).isClosed_le (fun p hp => (h.reg p hp).continuousAt.continuousWithinAt)
    continuousOn_const

-- begin internal

private theorem isClosed_below {g : ℝ → X 2 → ℝ}
    (hg : Continuous (fun p : X 4 => g (p 0) (D.θ p))) : IsClosed (D.below g) := by
  unfold below
  simp only [imp_iff_not_or, not_lt]
  exact h.isClosed_full.inter ((isClosed_le continuous_const D.rel_reg.continuous.norm).union
    (isClosed_le D.v_reg.continuous hg))

-- end internal

theorem isClosed_wedge : IsClosed D.wedge := /-impl-/
  h.isClosed_below (h.hi_reg.continuous.comp D.θ_reg.continuous)

theorem drumSet_core : D.DrumSet D.core := /-impl-/
  .cutAt _ ⟨by price [h.tail_pos], le_rfl⟩

theorem closed {s : Set (X 4)} (hs : D.DrumSet s) : IsClosed s := /-impl-/ by
  cases hs with
  | full => exact h.isClosed_full
  | wedge => exact h.isClosed_wedge
  | raise =>
    exact h.isClosed_below ((h.hi_reg.continuous.comp D.θ_reg.continuous).add continuous_const)
  | cutAt _ hd =>
    exact h.isClosed_below (h.graph_reg dip_step contDiff_const fun _ => hd.1).continuous
  | morph _ hχ _ => exact h.isClosed_below (h.graph_moving_reg hχ _).continuous

theorem axis_cove (τ : ℝ) : D.axis τ ∈ D.cove (20*D.tail) := /-impl-/
  interior_subset (h.axis_interior_cove _ (mul_pos (by norm_num) h.tail_pos))

theorem axis_mem {s : Set (X 4)} (hs : D.DrumSet s) (τ : ℝ) : D.axis τ ∈ s := /-impl-/ by
  have hf := interior_subset (h.cove_full (h.axis_cove τ))
  cases hs
  · exact hf
  all_goals
    refine ⟨hf, fun _ => ?_⟩
    simp_all only [v_axis, θ_axis, hi_zero, graph_zero, zero_add, le_refl]

theorem axis_mem_wedge (τ : ℝ) : D.axis τ ∈ D.wedge := /-impl-/
  h.axis_mem .wedge τ

end Sound

theorem DrumSet.subset_full {s : Set (X 4)} (hs : D.DrumSet s) : s ⊆ D.full := /-impl-/ by
  cases hs
  · exact Subset.rfl
  all_goals exact fun _ hp => hp.1

variable {δ : ℝ}

theorem InwardImage.hCones {φ : X 4 → X 4} (h : D.InwardImage φ δ)
    {s : Set (X 4)} (hs : D.DrumSet s) : Aug.HCones (φ '' s) δ := /-impl-/ fun x => by
  obtain ⟨v, hv, hi⟩ := h x
  exact ⟨v, hv, fun t => hi t s hs⟩

theorem Sturdy.hCones (h : D.Sturdy δ) {s : Set (X 4)} (hs : D.DrumSet s) :
    Aug.HCones s δ := /-impl-/ by simpa using h.inward.hCones hs

theorem Sturdy.valid (h : D.Sturdy δ) {s : Aug.Stage} (hs : s.D = D.wedge)
    (hL : 0 < s.L) (he : Periodic D.r s.L) : s.Valid := /-impl-/ by
  refine ⟨hL, hs.symm ▸ h.toSound.isClosed_wedge, ?_, ?_, ?_, δ, h.pos, hs.symm ▸ h.hCones .wedge⟩
  · rw [hs]; exact fun _ hp => hp.1.1
  · intro t
    change X.cons t _ ∈ s.D
    rw [hs, ← h.center]
    exact h.toSound.axis_mem_wedge t
  · intro t
    ext x
    have := D.wedge_echo (X.cons t x) he
    rw [← X.cons_add, add_zero, ← hs] at this
    exact this

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum
