module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

/-!
# The arena for the reflecting problem

For `d : Drum` the spatial domain is `d.base`, with boundary `d.rim`;
the spacetime region is `d.tube`, with boundary `d.wall`.

Here: topology, convexity, unique derivatives. Signed depth, collar
calculus, wall tangent space projection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Drum

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {d : Drum} {x y : V 3} {p q : V 4} {k : ℕ∞ω}

/-! ## Depth -/

/-- Signed depth (Euclidean inward distance to the wall; set to one for
`space`). -/
def depth : Drum → V 3 → ℝ
  | space => fun _ => 1
  | half => fun x => x 0
  | ball r _ => fun x => r - rad x

/-- Width up to which depth works for a collar: any depth strictly below. -/
def width : Drum → ℝ
  | space => 1
  | half => 1
  | ball r _ => r

lemma width_pos (d : Drum) : 0 < d.width := by cases d <;> simp [width, *]

lemma continuous_depth (d : Drum) : Continuous d.depth := by
  cases d with
  | space => exact continuous_const
  | half => exact continuous_apply _
  | ball => exact continuous_const.sub continuous_rad

private lemma ball_ne {r : ℝ} {hr : 0 < r}
    (h : (ball r hr).depth x < (ball r hr).width) : x ≠ 0 :=
  fun he => by simp [he, depth, width] at h

lemma contDiffAt_depth' (h : d.depth x < d.width) :
    ContDiffAt ℝ k d.depth x := by
  cases d with
  | space => exact contDiffAt_const
  | half => exact (contDiff_apply ℝ ℝ 0).contDiffAt
  | ball => exact contDiffAt_const.sub (contDiffAt_rad (ball_ne h))

lemma mem_base : x ∈ d.base ↔ 0 ≤ d.depth x := by
  cases d <;> simp [base, depth]

lemma mem_rim : x ∈ d.rim ↔ d.depth x = 0 := by
  cases d <;> simp [rim, depth, sub_eq_zero]
  exact eq_comm

lemma depth_lt_width (h : x ∈ d.rim) : d.depth x < d.width :=
  (mem_rim.mp h).trans_lt d.width_pos

lemma contDiffAt_depth (h : x ∈ d.rim) :
    ContDiffAt ℝ k d.depth x :=
  contDiffAt_depth' (depth_lt_width h)

lemma rim_subset_base (d : Drum) : d.rim ⊆ d.base :=
  fun _ h => mem_base.mpr (mem_rim.mp h).ge

lemma mem_tube : p ∈ d.tube ↔ sp p ∈ d.base := Iff.rfl
lemma mem_wall : p ∈ d.wall ↔ sp p ∈ d.rim := Iff.rfl

@[simp] lemma tx_mem_tube {t : ℝ} : tx t x ∈ d.tube ↔ x ∈ d.base := by
  rw [mem_tube, sp_tx]

@[simp] lemma tx_mem_wall {t : ℝ} : tx t x ∈ d.wall ↔ x ∈ d.rim := by
  rw [mem_wall, sp_tx]

lemma wall_subset_tube (d : Drum) : d.wall ⊆ d.tube :=
  preimage_mono d.rim_subset_base

@[simp] lemma base_space : space.base = univ := rfl
@[simp] lemma tube_space : space.tube = univ := rfl
@[simp] lemma rim_space : space.rim = ∅ := rfl
@[simp] lemma wall_space : space.wall = ∅ := rfl

/-! ## Closed, convex, unique derivatives -/

lemma isClosed_base (d : Drum) : IsClosed d.base := by
  rw [show d.base = {x | 0 ≤ d.depth x} from Set.ext fun _ => mem_base]
  exact isClosed_le continuous_const d.continuous_depth

lemma isClosed_rim (d : Drum) : IsClosed d.rim := by
  rw [show d.rim = {x | d.depth x = 0} from Set.ext fun _ => mem_rim]
  exact isClosed_eq d.continuous_depth continuous_const

lemma isClosed_tube (d : Drum) : IsClosed d.tube :=
  d.isClosed_base.preimage continuous_sp

lemma isClosed_wall (d : Drum) : IsClosed d.wall :=
  d.isClosed_rim.preimage continuous_sp

lemma diff_base : x ∈ d.base \ d.rim ↔ 0 < d.depth x := by
  rw [Set.mem_sdiff, mem_base, mem_rim, lt_iff_le_and_ne, ne_comm]

lemma base_mem_nhds (h : x ∈ d.base) (hn : x ∉ d.rim) : d.base ∈ 𝓝 x := by
  have hp := d.continuous_depth.continuousAt.eventually
    (lt_mem_nhds (diff_base.mp ⟨h, hn⟩))
  exact hp.mono fun _ hy => mem_base.mpr hy.le

lemma tube_mem_nhds (h : p ∈ d.tube) (hn : p ∉ d.wall) : d.tube ∈ 𝓝 p :=
  continuous_sp.continuousAt (base_mem_nhds h hn)

lemma convex_base (d : Drum) : Convex ℝ d.base := by
  cases d with
  | space => exact convex_univ
  | half =>
    intro x hx y hy a b ha hb _
    change 0 ≤ a * x 0 + b * y 0
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  | ball r _ =>
    intro x hx y hy a b ha hb hs
    refine (rad_add_le (a • x) (b • y)).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc
      _ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hs, one_mul]

lemma convex_tube (d : Drum) : Convex ℝ d.tube :=
  fun _ hp _ hq _ _ ha hb hs => d.convex_base hp hq ha hb hs

lemma interior_base_nonempty (d : Drum) : (interior d.base).Nonempty := by
  have : ∃ x, 0 < d.depth x := by
    cases d with
    | space => exact ⟨0, one_pos⟩
    | half => exact ⟨fun _ => 1, one_pos⟩
    | ball r hr => exact ⟨0, by simpa [depth] using hr⟩
  obtain ⟨x, hx⟩ := this
  obtain ⟨h, hn⟩ := diff_base.mpr hx
  exact ⟨x, mem_interior_iff_mem_nhds.mpr (base_mem_nhds h hn)⟩

lemma interior_tube_nonempty (d : Drum) : (interior d.tube).Nonempty := by
  obtain ⟨x, hx⟩ := d.interior_base_nonempty
  refine ⟨tx 0 x, mem_interior_iff_mem_nhds.mpr (continuous_sp.continuousAt ?_)⟩
  rw [sp_tx]
  exact mem_interior_iff_mem_nhds.mp hx

lemma uniqueDiffOn_base (d : Drum) : UniqueDiffOn ℝ d.base :=
  uniqueDiffOn_convex d.convex_base d.interior_base_nonempty

lemma uniqueDiffOn_tube (d : Drum) : UniqueDiffOn ℝ d.tube :=
  uniqueDiffOn_convex d.convex_tube d.interior_tube_nonempty

lemma closure_interior_base (d : Drum) : closure (interior d.base) = d.base := by
  rw [d.convex_base.closure_interior_eq_closure_of_nonempty_interior
      d.interior_base_nonempty,
    d.isClosed_base.closure_eq]

lemma closure_interior_tube (d : Drum) : closure (interior d.tube) = d.tube := by
  rw [d.convex_tube.closure_interior_eq_closure_of_nonempty_interior
      d.interior_tube_nonempty,
    d.isClosed_tube.closure_eq]

/-! ## Relative neighborhoods -/

lemma tendsto_tx (d : Drum) (t : ℝ) (x : V 3) :
    Tendsto (tx t) (𝓝[d.base] x) (𝓝[d.tube] (tx t x)) :=
  (continuousWithinAt_const.tx continuousWithinAt_id).tendsto_nhdsWithin
    fun _ hy => tx_mem_tube.mpr hy

lemma tendsto_tx_wall (d : Drum) (t : ℝ) (x : V 3) :
    Tendsto (tx t) (𝓝[d.rim] x) (𝓝[d.wall] (tx t x)) :=
  (continuousWithinAt_const.tx continuousWithinAt_id).tendsto_nhdsWithin
    fun _ hy => tx_mem_wall.mpr hy

lemma tendsto_sp (d : Drum) (p : V 4) :
    Tendsto sp (𝓝[d.tube] p) (𝓝[d.base] (sp p)) :=
  continuous_sp.continuousWithinAt.tendsto_nhdsWithin fun _ => id

lemma tendsto_sp_wall (d : Drum) (p : V 4) :
    Tendsto sp (𝓝[d.wall] p) (𝓝[d.rim] (sp p)) :=
  continuous_sp.continuousWithinAt.tendsto_nhdsWithin fun _ => id

/-! ## Normal and conormal -/

lemma contDiff_normal (d : Drum) : ContDiff ℝ k d.normal := by
  cases d with
  | space => exact contDiff_const
  | half => exact contDiff_const
  | ball r => exact contDiff_id.const_smul (-r⁻¹)

lemma conormal_eq (d : Drum) (p : V 4) :
    d.conormal p = tx 0 (d.normal (sp p)) := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma conormal_zero (d : Drum) (p : V 4) :
    d.conormal p 0 = 0 := rfl

@[simp] lemma conormal_succ (d : Drum) (p : V 4) (i : Fin 3) :
    d.conormal p i.succ = d.normal (sp p) i := by
  rw [conormal_eq, tx_succ]

lemma conormal_dot (d : Drum) (p v : V 4) :
    d.conormal p ⬝ᵥ v = d.normal (sp p) ⬝ᵥ sp v := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp [dotProduct, sp_apply]

lemma contDiff_conormal (d : Drum) : ContDiff ℝ k d.conormal := by
  rw [funext d.conormal_eq]
  exact contDiff_const.tx (d.contDiff_normal.comp contDiff_sp)

lemma normal_half (x : V 3) : half.normal x = Pi.single 0 1 := by
  funext i
  fin_cases i <;> rfl

private lemma ball_rim_ne {r : ℝ} {hr : 0 < r} (h : x ∈ (ball r hr).rim) :
    x ≠ 0 :=
  ball_ne (depth_lt_width h)

lemma normal_ball {r : ℝ} {hr : 0 < r} (h : x ∈ (ball r hr).rim) :
    (ball r hr).normal x = -dir x := by
  simp only [normal, dir, show rad x = r from h, neg_smul]

lemma normal_unit (h : x ∈ d.rim) : d.normal x ⬝ᵥ d.normal x = 1 := by
  cases d with
  | space => exact False.elim h
  | half => rw [normal_half, dotProduct_single_one, Pi.single_eq_same]
  | ball =>
    rw [normal_ball h, ← rad_eq_one, rad_neg]
    exact rad_dir (ball_rim_ne h)

lemma conormal_unit (h : p ∈ d.wall) : d.conormal p ⬝ᵥ d.conormal p = 1 := by
  rw [conormal_dot, conormal_eq, sp_tx]
  exact normal_unit h

lemma normal_dot_self (h : x ∈ d.rim) :
    CEFE.dot (d.normal x) (d.normal x) = 1 := by
  rw [← normal_unit h, dotProduct, Fin.sum_univ_three]
  rfl

lemma normal_ne_zero (h : x ∈ d.rim) : d.normal x ≠ 0 :=
  rad_pos_iff.mp ((rad_eq_one.mpr (normal_unit h)).symm ▸ one_pos)

lemma conormal_ne_zero (h : p ∈ d.wall) : d.conormal p ≠ 0 :=
  rad_pos_iff.mp ((rad_eq_one.mpr (conormal_unit h)).symm ▸ one_pos)

/-- Supporting half-space, quantified by depth. -/
lemma normal_support (h : x ∈ d.rim) (y : V 3) :
    d.depth y ≤ d.normal x ⬝ᵥ (y - x) := by
  cases d with
  | space => exact False.elim h
  | half =>
    rw [normal_half, single_one_dotProduct, Pi.sub_apply, show x 0 = 0 from h, sub_zero]
    exact le_rfl
  | ball r hr =>
    have hd := rad_dir (ball_rim_ne h)
    have he : dir x ⬝ᵥ x = r :=
      calc
        _ = dir x ⬝ᵥ rad x • dir x := by rw [rad_smul_dir]
        _ = _ := by
          rw [dotProduct_smul, rad_eq_one.mp hd, smul_eq_mul, mul_one]
          exact h
    rw [depth, normal_ball h, neg_dotProduct, dotProduct_sub, he, neg_sub]
    have hle := dotProduct_le (dir x) y
    rw [hd, one_mul] at hle
    exact sub_le_sub_left hle _

lemma conormal_support (h : p ∈ d.wall) (q : V 4) :
    d.depth (sp q) ≤ d.conormal p ⬝ᵥ (q - p) := by
  rw [conormal_dot, sp_sub]
  exact normal_support h _

/-! ## Projection -/

lemma project_ball (r : ℝ) (hr : 0 < r) (x : V 3) :
    (ball r hr).project x = r • dir x := by
  simp only [project, dir, smul_smul, div_eq_mul_inv]

lemma project_eq (h : x ∈ d.rim) : d.project x = x := by
  cases d with
  | space => rfl
  | half =>
    simp only [project]
    rw [← show x 0 = 0 from h, tx_sp]
  | ball r hr =>
    simp only [project]
    rw [show rad x = r from h, div_self hr.ne', one_smul]

lemma retract_eq (h : p ∈ d.wall) : d.retract p = p := by
  rw [retract, project_eq h, tx_sp]

@[simp] lemma sp_retract (d : Drum) (p : V 4) :
    sp (d.retract p) = d.project (sp p) := by
  rw [retract, sp_tx]

@[simp] lemma retract_zero (d : Drum) (p : V 4) :
    d.retract p 0 = p 0 := rfl

@[simp] lemma retract_tx (d : Drum) (t : ℝ) (x : V 3) :
    d.retract (tx t x) = tx t (d.project x) := by
  rw [retract, tx_zero, sp_tx]

lemma project_mem (h : d.depth x < d.width) : d.project x ∈ d.rim := by
  cases d with
  | space => exact False.elim (lt_irrefl _ h)
  | half => rfl
  | ball r hr =>
    change rad _ = _
    rw [project_ball, rad_smul, rad_dir (ball_ne h), abs_of_pos hr, mul_one]

lemma retract_mem (h : d.depth (sp p) < d.width) : d.retract p ∈ d.wall := by
  rw [mem_wall, sp_retract]
  exact project_mem h

lemma contDiffAt_project' (h : d.depth x < d.width) :
    ContDiffAt ℝ k d.project x := by
  cases d with
  | space => exact contDiffAt_id
  | half => exact contDiffAt_const.tx contDiff_sp.contDiffAt
  | ball r hr =>
    rw [funext (project_ball r hr)]
    exact (contDiffAt_dir (ball_ne h)).const_smul r

lemma contDiffAt_project (h : x ∈ d.rim) : ContDiffAt ℝ k d.project x :=
  contDiffAt_project' (depth_lt_width h)

lemma contDiffAt_retract' (h : d.depth (sp p) < d.width) :
    ContDiffAt ℝ k d.retract p :=
  (contDiff_apply ℝ ℝ 0).contDiffAt.tx ((contDiffAt_project' h).comp p contDiff_sp.contDiffAt)

lemma contDiffAt_retract (h : p ∈ d.wall) : ContDiffAt ℝ k d.retract p :=
  contDiffAt_retract' (depth_lt_width h)

lemma eventually_depth' (h : d.depth x < d.width) :
    ∀ᶠ y in 𝓝 x, d.depth y < d.width :=
  d.continuous_depth.continuousAt (Iio_mem_nhds h)

lemma eventually_depth (h : x ∈ d.rim) :
    ∀ᶠ y in 𝓝 x, d.depth y < d.width :=
  eventually_depth' (depth_lt_width h)

lemma eventually_depth_wall (h : p ∈ d.wall) :
    ∀ᶠ q in 𝓝 p, d.depth (sp q) < d.width :=
  continuous_sp.continuousAt (eventually_depth h)

lemma tendsto_project' (h : d.depth x < d.width) :
    Tendsto d.project (𝓝 x) (𝓝[d.rim] (d.project x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (contDiffAt_project' (k := 0) h).continuousAt
    ((eventually_depth' h).mono fun _ => project_mem)

lemma tendsto_project (h : x ∈ d.rim) :
    Tendsto d.project (𝓝 x) (𝓝[d.rim] x) := by
  simpa only [project_eq h] using tendsto_project' (depth_lt_width h)

lemma tendsto_retract' (h : d.depth (sp p) < d.width) :
    Tendsto d.retract (𝓝 p) (𝓝[d.wall] (d.retract p)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (contDiffAt_retract' (k := 0) h).continuousAt
    ((continuous_sp.continuousAt.eventually (eventually_depth' h)).mono fun _ => retract_mem)

lemma tendsto_retract (h : p ∈ d.wall) :
    Tendsto d.retract (𝓝 p) (𝓝[d.wall] p) := by
  simpa only [retract_eq h] using tendsto_retract' (depth_lt_width h)

/-! ## Collar formulas

For rim x, use points `x + s • d.normal x` with s below the width.
Depth = s, projection = x, giving a collar parametrization.
Similarly for spacetime.
-/

private lemma half_step (h : x ∈ half.rim) (s : ℝ) :
    x + s • half.normal x = tx s (sp x) := by
  rw [normal_half, ← tx_single_zero, ← tx_smul, mul_one, smul_zero]
  calc
    _ = tx (x 0) (sp x) + tx s 0 := by rw [tx_sp]
    _ = tx s (sp x) := by rw [← tx_add, show x 0 = 0 from h, zero_add, add_zero]

private lemma ball_step {r : ℝ} {hr : 0 < r} (h : x ∈ (ball r hr).rim) (s : ℝ) :
    x + s • (ball r hr).normal x = (r - s) • dir x := by
  rw [normal_ball h, smul_neg, sub_smul, ← show rad x = r from h, rad_smul_dir,
    sub_eq_add_neg]

lemma depth_step (h : x ∈ d.rim) {s : ℝ} (hs : s < d.width) :
    d.depth (x + s • d.normal x) = s := by
  cases d with
  | space => exact False.elim h
  | half => rw [half_step h]; rfl
  | ball r hr =>
    change s < r at hs
    rw [ball_step h]
    simp only [depth, rad_smul]
    rw [rad_dir (ball_rim_ne h), mul_one, abs_of_pos (sub_pos.mpr hs), sub_sub_cancel]

lemma project_step (h : x ∈ d.rim) {s : ℝ} (hs : s < d.width) :
    d.project (x + s • d.normal x) = x := by
  cases d with
  | space => exact False.elim h
  | half =>
    rw [half_step h]
    simp only [project, sp_tx]
    exact project_eq h
  | ball r hr =>
    change s < r at hs
    rw [ball_step h, project_ball, dir_smul (sub_pos.mpr hs), dir_dir,
      ← show rad x = r from h, rad_smul_dir]

lemma step_project (h : d.depth x < d.width) :
    d.project x + d.depth x • d.normal (d.project x) = x := by
  cases d with
  | space => exact False.elim (lt_irrefl _ h)
  | half =>
    rw [half_step (project_mem h)]
    simp only [depth, project, sp_tx, tx_sp]
  | ball r hr =>
    rw [ball_step (project_mem h), project_ball, dir_smul hr, dir_dir]
    simp only [depth, sub_sub_cancel, rad_smul_dir]

lemma conormal_step_eq (d : Drum) (p : V 4) (s : ℝ) :
    p + s • d.conormal p = tx (p 0) (sp p + s • d.normal (sp p)) := by
  rw [conormal_eq, ← tx_smul, mul_zero]
  calc
    _ = tx (p 0) (sp p) + _ := by rw [tx_sp]
    _ = _ := by rw [← tx_add, add_zero]

lemma depth_conormal_step (h : p ∈ d.wall) {s : ℝ} (hs : s < d.width) :
    d.depth (sp (p + s • d.conormal p)) = s := by
  rw [conormal_step_eq, sp_tx]
  exact depth_step h hs

lemma retract_step (h : p ∈ d.wall) {s : ℝ} (hs : s < d.width) :
    d.retract (p + s • d.conormal p) = p := by
  rw [conormal_step_eq, retract_tx, project_step h hs, tx_sp]

lemma step_retract (h : d.depth (sp p) < d.width) :
    d.retract p + d.depth (sp p) • d.conormal (d.retract p) = p := by
  rw [conormal_step_eq, retract_zero, sp_retract, step_project h, tx_sp]

/-! ## Rim and wall are the boundary -/

lemma base_notMem_nhds (h : x ∈ d.rim) : d.base ∉ 𝓝 x := by
  intro hm
  have hc : Tendsto (fun s : ℝ => x + s • d.normal x) (𝓝[<] 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x + s • d.normal x) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousAt.continuousWithinAt (s := Iio 0) (x := 0)
  obtain ⟨s, hs, hm⟩ := ((eventually_mem_nhdsWithin).and
    (hc.eventually (eventually_mem_set.mpr hm))).exists
  change s < 0 at hs
  have hb := mem_base.mp hm
  rw [depth_step h (hs.trans d.width_pos)] at hb
  exact hs.not_ge hb

lemma tube_notMem_nhds (h : p ∈ d.wall) : d.tube ∉ 𝓝 p := by
  intro hm
  have hc : Tendsto (tx (p 0)) (𝓝 (sp p)) (𝓝 p) :=
    tx_sp p ▸ (continuousAt_const.tx continuousAt_id).tendsto
  exact base_notMem_nhds h (mem_of_superset (hc hm) fun _ => tx_mem_tube.mp)

lemma interior_base (d : Drum) : interior d.base = d.base \ d.rim := by
  ext x
  rw [mem_interior_iff_mem_nhds]
  exact ⟨fun h => ⟨mem_of_mem_nhds h, fun hn => base_notMem_nhds hn h⟩,
    fun h => base_mem_nhds h.1 h.2⟩

lemma interior_tube (d : Drum) : interior d.tube = d.tube \ d.wall := by
  ext p
  rw [mem_interior_iff_mem_nhds]
  exact ⟨fun h => ⟨mem_of_mem_nhds h, fun hn => tube_notMem_nhds hn h⟩,
    fun h => tube_mem_nhds h.1 h.2⟩

lemma frontier_base (d : Drum) : frontier d.base = d.rim := by
  rw [frontier, d.isClosed_base.closure_eq, d.interior_base,
    sdiff_sdiff_right_self, inter_eq_self_of_subset_right d.rim_subset_base]

lemma frontier_tube (d : Drum) : frontier d.tube = d.wall := by
  rw [frontier, d.isClosed_tube.closure_eq, d.interior_tube,
    sdiff_sdiff_right_self, inter_eq_self_of_subset_right d.wall_subset_tube]

/-! ## Collar derivatives -/

lemma differentiableAt_depth' (h : d.depth x < d.width) :
    DifferentiableAt ℝ d.depth x :=
  (contDiffAt_depth' h).differentiableAt one_ne_zero

lemma differentiableAt_project (h : x ∈ d.rim) :
    DifferentiableAt ℝ d.project x :=
  (contDiffAt_project h).differentiableAt one_ne_zero

lemma differentiableAt_retract (h : p ∈ d.wall) :
    DifferentiableAt ℝ d.retract p :=
  (contDiffAt_retract h).differentiableAt one_ne_zero

lemma fderiv_depth' (h : d.depth x < d.width) (v : V 3) :
    fderiv ℝ d.depth x v = d.normal (d.project x) ⬝ᵥ v := by
  cases d with
  | space => exact False.elim (lt_irrefl _ h)
  | half =>
    rw [normal_half, single_one_dotProduct]
    change fderiv ℝ (ContinuousLinearMap.proj 0 : V 3 →L[ℝ] ℝ) x v = v 0
    rw [ContinuousLinearMap.fderiv]
    rfl
  | ball r hr =>
    rw [depth, fderiv_const_sub, neg_apply, fderiv_rad (ball_ne h),
      normal_ball (project_mem h), project_ball, dir_smul hr, dir_dir, neg_dotProduct]

lemma fderiv_depth (h : x ∈ d.rim) (v : V 3) :
    fderiv ℝ d.depth x v = d.normal x ⬝ᵥ v := by
  rw [fderiv_depth' (depth_lt_width h), project_eq h]

lemma fderiv_depth_sp' (h : d.depth (sp p) < d.width) (v : V 4) :
    fderiv ℝ (d.depth ∘ sp) p v = d.conormal (d.retract p) ⬝ᵥ v := by
  rw [fderiv_comp p (differentiableAt_depth' h) (differentiable_sp p),
    ContinuousLinearMap.comp_apply, fderiv_depth' h, conormal_dot, sp_retract,
    show fderiv ℝ sp p = spCLM 3 from (spCLM 3).fderiv]
  rfl

lemma fderiv_depth_sp (h : p ∈ d.wall) (v : V 4) :
    fderiv ℝ (d.depth ∘ sp) p v = d.conormal p ⬝ᵥ v := by
  rw [fderiv_depth_sp' (depth_lt_width h), retract_eq h]

private lemma fderiv_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {π : E → E} {r : E → ℝ} {n : E → E}
    (he : ∀ᶠ y in 𝓝 x, π y + r y • n y = y)
    (hr : DifferentiableAt ℝ r x) (hn : DifferentiableAt ℝ n x)
    (hz : r x = 0) (v : E) :
    fderiv ℝ π x v = v - fderiv ℝ r x v • n x := by
  have he' : π =ᶠ[𝓝 x] (fun y => y - r y • n y) :=
    he.mono fun _ => eq_sub_iff_add_eq.mpr
  rw [he'.fderiv_eq, fderiv_fun_sub differentiableAt_fun_id (hr.fun_smul hn),
    fderiv_fun_smul hr hn, hz, zero_smul, zero_add, fderiv_fun_id]
  rfl

lemma fderiv_project (h : x ∈ d.rim) (v : V 3) :
    fderiv ℝ d.project x v = v - (d.normal x ⬝ᵥ v) • d.normal x := by
  have hn : DifferentiableAt ℝ (d.normal ∘ d.project) x :=
    (d.contDiff_normal.differentiable one_ne_zero _).comp x (differentiableAt_project h)
  rw [fderiv_aux (he := (eventually_depth h).mono fun _ hy => step_project hy)
      (hr := differentiableAt_depth' (depth_lt_width h)) (hn := hn) (hz := mem_rim.mp h),
    fderiv_depth h, project_eq h]

lemma fderiv_retract (h : p ∈ d.wall) (v : V 4) :
    fderiv ℝ d.retract p v = v - (d.conormal p ⬝ᵥ v) • d.conormal p := by
  have hr : DifferentiableAt ℝ (d.depth ∘ sp) p :=
    (differentiableAt_depth' (depth_lt_width h)).comp p (differentiable_sp p)
  have hn : DifferentiableAt ℝ (d.conormal ∘ d.retract) p :=
    (d.contDiff_conormal.differentiable one_ne_zero _).comp p (differentiableAt_retract h)
  rw [fderiv_aux (r := d.depth ∘ sp)
      (he := (eventually_depth_wall h).mono fun _ hy => step_retract hy)
      (hr := hr) (hn := hn) (hz := mem_rim.mp h),
    fderiv_depth_sp h, retract_eq h]

/-! ## Tangent projection -/

lemma tang_eq (d : Drum) (p : V 4) :
    d.tang p = 1 - Matrix.vecMulVec (d.conormal p) (d.conormal p) := rfl

lemma tang_apply (d : Drum) (p : V 4) (i j : Fin 4) :
    d.tang p i j = (1 : Mat 4 4) i j - d.conormal p i * d.conormal p j := rfl

lemma contDiff_tang (d : Drum) : ContDiff ℝ k d.tang := by
  have hc (i : Fin 4) : ContDiff ℝ k (fun p => d.conormal p i) :=
    (contDiff_pi.mp d.contDiff_conormal) i
  change ContDiff ℝ k (fun p i j => d.tang p i j)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [tang_apply]
  exact contDiff_const.sub ((hc i).mul (hc j))

lemma tang_transpose (d : Drum) (p : V 4) : (d.tang p)ᵀ = d.tang p := by
  rw [tang_eq, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_vecMulVec]

lemma tang_mulVec (d : Drum) (p v : V 4) :
    d.tang p *ᵥ v = v - (d.conormal p ⬝ᵥ v) • d.conormal p := by
  rw [tang_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul]

lemma tang_mulVec_eq {v : V 4} (hv : d.conormal p ⬝ᵥ v = 0) : d.tang p *ᵥ v = v := by
  rw [tang_mulVec, hv, zero_smul, sub_zero]

lemma tang_conormal (h : p ∈ d.wall) : d.tang p *ᵥ d.conormal p = 0 := by
  rw [tang_mulVec, conormal_unit h, one_smul, sub_self]

lemma conormal_dot_tang (h : p ∈ d.wall) (v : V 4) :
    d.conormal p ⬝ᵥ (d.tang p *ᵥ v) = 0 := by
  rw [tang_mulVec, dotProduct_sub, dotProduct_smul, conormal_unit h, smul_eq_mul, mul_one,
    sub_self]

lemma tang_idem (h : p ∈ d.wall) : d.tang p * d.tang p = d.tang p := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, tang_mulVec_eq (conormal_dot_tang h _)]

lemma fderiv_retract_eq_tang (h : p ∈ d.wall) (v : V 4) :
    fderiv ℝ d.retract p v = d.tang p *ᵥ v := by
  rw [fderiv_retract h, tang_mulVec]

lemma jacmat_retract (h : p ∈ d.wall) :
    jacmat d.retract p = d.tang p := by
  ext i j
  rw [jacmat_apply, pd, fderiv_retract_eq_tang h, Matrix.mulVec_single_one]
  rfl

/-! ## Derivatives restricted to the tangent space -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fderiv_congr_wall {f g : V 4 → E}
    (h : p ∈ d.wall) (he : f =ᶠ[𝓝[d.wall] p] g)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    {v : V 4} (hv : d.conormal p ⬝ᵥ v = 0) :
    fderiv ℝ f p v = fderiv ℝ g p v := by
  have he' := (he.comp_tendsto (tendsto_retract h)).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p (by rwa [retract_eq h]) (differentiableAt_retract h),
    fderiv_comp p (by rwa [retract_eq h]) (differentiableAt_retract h),
    retract_eq h] at he'
  simpa only [ContinuousLinearMap.comp_apply, fderiv_retract_eq_tang h,
    tang_mulVec_eq hv] using DFunLike.congr_fun he' v

lemma fderiv_congr_rim {f g : V 3 → E}
    (h : x ∈ d.rim) (he : f =ᶠ[𝓝[d.rim] x] g)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    {v : V 3} (hv : d.normal x ⬝ᵥ v = 0) :
    fderiv ℝ f x v = fderiv ℝ g x v := by
  have he' := (he.comp_tendsto (tendsto_project h)).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (by rwa [project_eq h]) (differentiableAt_project h),
    fderiv_comp x (by rwa [project_eq h]) (differentiableAt_project h),
    project_eq h] at he'
  simpa only [ContinuousLinearMap.comp_apply, fderiv_project h, hv, zero_smul, sub_zero]
    using DFunLike.congr_fun he' v

end

/-! ## Commutation with angular slow-down -/

lemma allows_one (d : Drum) : d.Allows 1 :=
  ⟨one_pos, .inl rfl⟩

lemma slow_conormal {α : ℝ} (h : d.Allows α) (p : V 4) (i : Fin 4) :
    slow α i * d.conormal p i = d.conormal p i := by
  rcases h.2 with rfl | rfl | rfl
  · rw [show slow 1 i = 1 by fin_cases i <;> rfl, one_mul]
  · rw [conormal_eq, show space.normal (sp p) = 0 by rfl, tx_zero_zero, Pi.zero_apply,
      mul_zero]
  · rw [conormal_eq, normal_half, tx_single_succ]
    by_cases hi : i = (0 : Fin 3).succ
    · rw [hi, show slow α (0 : Fin 3).succ = 1 by rfl, one_mul]
    · rw [Pi.single_eq_of_ne hi, mul_zero]

lemma slow_tang {α : ℝ} (h : d.Allows α) (p : V 4) (i j : Fin 4) :
    slow α i * d.tang p i j = slow α j * d.tang p i j := by
  by_cases he : i = j
  · rw [he]
  rw [tang_apply, Matrix.one_apply_ne he, zero_sub, mul_neg, mul_neg,
    ← mul_assoc, slow_conormal h, mul_left_comm (slow α j), slow_conormal h]

/-! ## Collar charts

For `d ≠ space`, two charts indexed by b : Bool. The first coordinate
is depth. They are defined up to the collar width, with no lower limit on
depth. On the ball the remaining coordinates are stereographic, as in
`Man.Sphere`. On half both charts are the identity.
-/

section

/-- Map into the rim (except for `space`). -/
def surface : Drum → Bool → V 2 → V 3
  | space => fun _ _ => 0
  | half => fun _ => tx 0
  | ball r _ => fun b z => r • sph.param b z

/-- Angular coordinates on rim in chart. -/
def angle : Drum → Bool → V 3 → V 2
  | space => fun _ _ => 0
  | half => fun _ => sp
  | ball r _ => fun b x => sph.proj b (r⁻¹ • x)

/-- Where `angle` works. -/
def face : Drum → Bool → Set (V 3)
  | space => fun _ => ∅
  | half => fun _ => univ
  | ball r _ => fun b => {x | sph.denom b (r⁻¹ • x) ≠ 0}

lemma isOpen_face (d : Drum) (b : Bool) : IsOpen (d.face b) := by
  cases d with
  | space => exact isOpen_empty
  | half => exact isOpen_univ
  | ball r =>
    exact isOpen_ne_fun
      ((sph.contDiff_denom b 0).continuous.comp (continuous_id.const_smul r⁻¹))
      continuous_const

lemma contDiff_surface (d : Drum) (b : Bool) : ContDiff ℝ k (d.surface b) := by
  cases d with
  | space => exact contDiff_const
  | half => exact contDiff_const.tx contDiff_id
  | ball r => exact (sph.contDiff_param b k).const_smul r

lemma contDiffAt_angle {b : Bool} (h : x ∈ d.face b) :
    ContDiffAt ℝ k (d.angle b) x := by
  cases d with
  | space => exact contDiffAt_const
  | half => exact contDiff_sp.contDiffAt
  | ball r =>
    exact (sph.contDiffAt_proj b k h).comp x ((contDiff_id.const_smul r⁻¹).contDiffAt)

lemma surface_mem (hd : d ≠ space) (b : Bool) (z : V 2) :
    d.surface b z ∈ d.rim := by
  cases d with
  | space => exact (hd rfl).elim
  | half => rfl
  | ball r hr =>
    change rad (r • sph.param b z) = r
    rw [rad_smul, abs_of_pos hr, rad_eq_one.mpr (sph.param_unit b z), mul_one]

lemma surface_mem_face (hd : d ≠ space) (b : Bool) (z : V 2) :
    d.surface b z ∈ d.face b := by
  cases d with
  | space => exact (hd rfl).elim
  | half => trivial
  | ball r hr =>
    change sph.denom b (r⁻¹ • r • sph.param b z) ≠ 0
    rw [inv_smul_smul₀ hr.ne', sph.denom_param]
    exact (sph.factor_pos z).ne'

lemma angle_surface (hd : d ≠ space) (b : Bool) (z : V 2) :
    d.angle b (d.surface b z) = z := by
  cases d with
  | space => exact (hd rfl).elim
  | half => exact sp_tx 0 z
  | ball r hr =>
    change sph.proj b (r⁻¹ • r • sph.param b z) = z
    rw [inv_smul_smul₀ hr.ne', sph.proj_param]

private lemma rim_ball_unit {r : ℝ} {hr : 0 < r} (h : x ∈ (ball r hr).rim) :
    (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1 := by
  rw [← rad_eq_one, rad_smul, abs_of_pos (inv_pos.mpr hr), show rad x = r from h,
    inv_mul_cancel₀ hr.ne']

lemma surface_angle (h : x ∈ d.rim) {b : Bool} (hf : x ∈ d.face b) :
    d.surface b (d.angle b x) = x := by
  cases d with
  | space => exact False.elim h
  | half => exact project_eq h
  | ball r hr =>
    change r • sph.param b (sph.proj b (r⁻¹ • x)) = x
    rw [sph.param_proj b (rim_ball_unit h) hf, smul_inv_smul₀ hr.ne']

lemma face_cover (h : x ∈ d.rim) : ∃ b, x ∈ d.face b := by
  cases d with
  | space => exact False.elim h
  | half => exact ⟨true, trivial⟩
  | ball r hr =>
    let u : sph.Points 2 := ⟨r⁻¹ • x, rim_ball_unit h⟩
    exact ⟨_, (one_pos.trans_le (sph.denom_side u)).ne'⟩

lemma chartCont (d : Drum) (b : Bool) (hw : d.depth x < d.width)
    (hf : d.project x ∈ d.face b) :
    ContDiffAt ℝ k (fun y => tx (d.depth y) (d.angle b (d.project y))) x :=
  (contDiffAt_depth' hw).tx ((contDiffAt_angle hf).comp x (contDiffAt_project' hw))

lemma invCont (d : Drum) (b : Bool) :
    ContDiff ℝ k (fun y : V 3 =>
      d.surface b (sp y) + y 0 • d.normal (d.surface b (sp y))) :=
  let h := (d.contDiff_surface (k := k) b).comp contDiff_sp
  h.add ((contDiff_apply ℝ ℝ 0).smul (d.contDiff_normal.comp h))

lemma not_space (h : x ∈ d.rim) : d ≠ space := by
  rintro rfl
  exact h

/-- Collar chart. -/
def chart (d : Drum) (b : Bool) : OpenPartialHomeomorph (V 3) (V 3) where
  source := {x | d.depth x < d.width ∧ d.project x ∈ d.face b}
  target := {y | d ≠ space ∧ y 0 < d.width}
  toFun x := tx (d.depth x) (d.angle b (d.project x))
  invFun y := d.surface b (sp y) + y 0 • d.normal (d.surface b (sp y))
  map_source' := fun _ h => ⟨not_space (project_mem h.1), h.1⟩
  map_target' := by
    rintro y ⟨hd, hy⟩
    have hz := surface_mem hd b (sp y)
    exact ⟨(depth_step hz hy).trans_lt hy,
      (project_step hz hy).symm ▸ surface_mem_face hd b (sp y)⟩
  left_inv' := by
    rintro x ⟨hw, hf⟩
    rw [sp_tx, tx_zero, surface_angle (project_mem hw) hf, step_project hw]
  right_inv' := by
    rintro y ⟨hd, hy⟩
    have hz := surface_mem hd b (sp y)
    rw [depth_step hz hy, project_step hz hy, angle_surface hd, tx_sp]
  open_source := isOpen_iff_mem_nhds.mpr fun _ h =>
    (eventually_depth' h.1).and
      ((contDiffAt_project' (k := 0) h.1).continuousAt ((d.isOpen_face b).mem_nhds h.2))
  open_target := isOpen_iff_mem_nhds.mpr fun y hy => mem_of_superset
    ((continuous_apply 0).continuousAt (x := y) (Iio_mem_nhds hy.2))
    (fun _ h => ⟨hy.1, h⟩)
  continuousOn_toFun := fun _ h =>
    (d.chartCont (k := 0) b h.1 h.2).continuousAt.continuousWithinAt
  continuousOn_invFun := (d.invCont (k := 0) b).continuous.continuousOn

variable {b : Bool}

lemma mem_chart_source : x ∈ (d.chart b).source ↔
    d.depth x < d.width ∧ d.project x ∈ d.face b := Iff.rfl

lemma mem_chart_target : y ∈ (d.chart b).target ↔
    d ≠ space ∧ y 0 < d.width := Iff.rfl

lemma contDiffAt_chart (h : x ∈ (d.chart b).source) :
    ContDiffAt ℝ k (d.chart b) x :=
  d.chartCont b h.1 h.2

lemma contDiff_chart_symm (d : Drum) (b : Bool) :
    ContDiff ℝ k (d.chart b).symm := d.invCont b

lemma chart_cover' (h : d.depth x < d.width) : ∃ b, x ∈ (d.chart b).source := by
  obtain ⟨b, hb⟩ := face_cover (project_mem h)
  exact ⟨b, h, hb⟩

lemma chart_cover (h : x ∈ d.rim) : ∃ b, x ∈ (d.chart b).source :=
  chart_cover' (depth_lt_width h)

lemma chart_apply (d : Drum) (b : Bool) (x : V 3) :
    d.chart b x = tx (d.depth x) (d.angle b (d.project x)) := rfl

lemma chart_symm_apply (d : Drum) (b : Bool) (y : V 3) :
    (d.chart b).symm y =
      d.surface b (sp y) + y 0 • d.normal (d.surface b (sp y)) := rfl

lemma chart_symm_tx (d : Drum) (b : Bool) (s : ℝ) (z : V 2) :
    (d.chart b).symm (tx s z) = d.surface b z + s • d.normal (d.surface b z) := by
  rw [chart_symm_apply, sp_tx, tx_zero]

lemma chart_zero (d : Drum) (b : Bool) (x : V 3) :
    d.chart b x 0 = d.depth x := rfl

lemma chart_step (b : Bool) (h : x ∈ d.rim) {s : ℝ} (hs : s < d.width) :
    d.chart b (x + s • d.normal x) = tx s (d.angle b x) := by
  rw [chart_apply, depth_step h hs, project_step h hs]

lemma step_mem_source (h : x ∈ (d.chart b).source) (hx : x ∈ d.rim)
    {s : ℝ} (hs : s < d.width) :
    x + s • d.normal x ∈ (d.chart b).source := by
  rw [mem_chart_source, depth_step hx hs, project_step hx hs]
  exact ⟨hs, by simpa only [project_eq hx] using h.2⟩

lemma depth_chart_symm (h : y ∈ (d.chart b).target) :
    d.depth ((d.chart b).symm y) = y 0 := by
  rw [← chart_zero d b, (d.chart b).right_inv h]

lemma project_chart_symm (h : y ∈ (d.chart b).target) :
    d.project ((d.chart b).symm y) = d.surface b (sp y) :=
  project_step (surface_mem h.1 b (sp y)) h.2

lemma chart_mem_base : d.chart b x ∈ half.base ↔ x ∈ d.base :=
  mem_base.symm

lemma chart_mem_rim : d.chart b x ∈ half.rim ↔ x ∈ d.rim :=
  mem_rim.symm

lemma chart_symm_mem_base (h : y ∈ (d.chart b).target) :
    (d.chart b).symm y ∈ d.base ↔ y ∈ half.base := by
  rw [mem_base, depth_chart_symm h]
  rfl

lemma chart_symm_mem_rim (h : y ∈ (d.chart b).target) :
    (d.chart b).symm y ∈ d.rim ↔ y ∈ half.rim := by
  rw [mem_rim, depth_chart_symm h]
  rfl

lemma project_mem_source (h : x ∈ (d.chart b).source) :
    d.project x ∈ (d.chart b).source := by
  rw [mem_chart_source, project_eq (project_mem h.1)]
  exact ⟨depth_lt_width (project_mem h.1), h.2⟩

lemma chart_project (b : Bool) (h : d.depth x < d.width) :
    d.chart b (d.project x) = half.project (d.chart b x) := by
  rw [chart_apply, project_eq (project_mem h), mem_rim.mp (project_mem h), chart_apply]
  simp only [project, sp_tx]

lemma chart_half (b : Bool) : ⇑(half.chart b) = id := by
  funext x
  change tx (x 0) (sp (tx 0 (sp x))) = x
  rw [sp_tx, tx_sp]

lemma chart_half_symm (b : Bool) : ⇑(half.chart b).symm = id := by
  funext y
  rw [chart_symm_apply, half_step (surface_mem (show half ≠ space by simp) b (sp y))]
  change tx (y 0) (sp (tx 0 (sp y))) = y
  rw [sp_tx, tx_sp]

lemma pd_chart_symm (d : Drum) (b : Bool) (y : V 3) :
    pd 0 (d.chart b).symm y = d.normal (d.surface b (sp y)) := by
  let a := d.surface b (sp y)
  have hf := (d.contDiff_chart_symm b).differentiable one_ne_zero (tx (y 0) (sp y))
  have h := hasDerivAt_tx_left hf
  rw [tx_sp, show (fun u => (d.chart b).symm (tx u (sp y))) =
    (fun u => a + u • d.normal a) from funext fun _ => chart_symm_tx ..] at h
  refine h.unique ?_
  exact (show HasDerivAt (fun u : ℝ => u • d.normal a) (d.normal a) (y 0) from
    ((ContinuousLinearMap.toSpanSingleton ℝ (d.normal a)).hasFDerivAt)).const_add a

lemma jacmat_chart_zero (h : x ∈ (d.chart b).source) (i : Fin 3) :
    jacmat (d.chart b) x 0 i = d.normal (d.project x) i := by
  rw [jacmat_apply, ← pd_apply ((contDiffAt_chart h).differentiableAt one_ne_zero)]
  change fderiv ℝ d.depth x (Pi.single i 1) = _
  rw [fderiv_depth' h.1, dotProduct_single_one]

lemma fderiv_chart_normal (h : x ∈ (d.chart b).source) :
    fderiv ℝ (d.chart b) x (d.normal (d.project x)) = Pi.single 0 1 := by
  let e := d.chart b
  have he : e.symm (e x) = x := e.left_inv h
  have hd : DifferentiableAt ℝ e (e.symm (e x)) :=
    he.symm ▸ (contDiffAt_chart h).differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ e.symm (e x) :=
    (d.contDiff_chart_symm b).differentiable one_ne_zero _
  have heq : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id :=
    (eventually_mem_set.mpr (e.open_target.mem_nhds (e.map_source h))).mono
      fun _ => e.right_inv
  have hp : pd 0 (e ∘ e.symm) (e x) = Pi.single 0 1 := by
    rw [← pd_id (x := e x), pd, pd, heq.fderiv_eq]
  rw [pd_comp hd hd', he, pd_chart_symm,
    ← project_chart_symm (e.map_source h), he] at hp
  exact hp

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Drum
