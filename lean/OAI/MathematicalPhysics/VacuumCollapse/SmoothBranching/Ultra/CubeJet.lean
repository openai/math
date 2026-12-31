module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Levels
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Cubes and jets in the ultrapower

* `cube_of_tiny`: to bound N, enough to bound tiny faces.
* `jet_of_affine_on`: top-difference bounds on affine cubes through
  dimension k (tested only at tiny mesh) imply regularity through
  each j < k with jet bounds. Also `jet_of_affine_cd` with no loss
  of order if already smooth.
* `cube_of_jet_on`: jets bound cube norms (convex set). There's also
  a version for bounds all over a halo; and `cube_of_jet_near` if given
  jet bounds only near vertices (no convexity or small mesh needed).
* `cube_of_contDiffAt`: standard function on a compact set.
* `cube_of_affine_on`: affine bounds to general cubes through same order.
* `allJetAt_iff_cube_halo`, etc.: equivalences through all standard orders.

Many statements here require the error budget to be closed under powers
by the order k. For standard k pass `.const k`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open scoped Grow

open Filter Metric Topology
open scoped FastInstances FastInstances.Normed

variable {b : Budget} {k j : Hy ℕ} {A B D R : Hy ℝ}
  {c : Hy Box}

/-! ## Reduction to tiny mesh -/

section

open Finset

variable {E : Type*} [SeminormedAddCommGroup E]

private theorem peel_cost {t L X Y Z : ℝ} (ht : 0 < t) (hl : 3*t ≤ L) (hL : L ≤ 1)
    (hx : 0 ≤ X) (hz : Z ≤ Y+X) :
    (X + Z/L) * t ≤ max X Y := by
  let M := max X Y
  have hM : 0 ≤ M := hx.trans (le_max_left ..)
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  change _ ≤ M
  rw [← mul_div_cancel_right₀ X hp.ne', ← add_div, div_mul_eq_mul_div]
  refine (div_le_iff₀ hp).mpr ?_
  calc
    _ ≤ (M*1 + (M+M)) * t :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul (le_max_left ..) hL hp.le hM)
          (hz.trans (add_le_add (le_max_right ..) (le_max_left ..)))) ht.le
    _ = M*(3*t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl hM

/-- Control the norm by that on a small-mesh face. -/
theorem Box.exists_face_mesh (b : Box) (x : Cu E) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ f : Face, f.In b.axes ∧ (f.box b).mesh ≤ 3*t ∧
      b.N x * t^b.dim ≤ (f.box b).N (f.pull x) := by
  induction b using (measure Box.dim).wf.induction generalizing x with
  | h b ih =>
    by_cases h : ∀ i ∈ b.axes, b.len i ≤ 3*t
    · refine ⟨.full b.axes, Face.full_in Subset.rfl,
        b.mesh_le_iff.mpr ⟨by positivity, h⟩, ?_⟩
      refine le_trans ?_ (b.N_congr (fun _ hi => (Face.pull_full x hi).symm)).le
      exact mul_le_of_le_one_right (b.N_nonneg x) (pow_le_one₀ ht.le ht1)
    push Not at h
    obtain ⟨i, hi, hl⟩ := h
    let c := b.erase i
    have ha : b.N x * t^b.dim ≤ max (c.N x) (c.N (cshift {i} x)) * t^c.dim := by
      rw [← b.dim_erase_add_one hi, pow_succ', ← mul_assoc, b.N_peel hi]
      exact mul_le_mul_of_nonneg_right
        (peel_cost ht hl.le (b.le_one i) (c.N_nonneg _) (c.N_sub_le ..)) (by positivity)
    rcases le_total (c.N (cshift {i} x)) (c.N x) with he|he
    · obtain ⟨f, hf, hm, hN⟩ := ih c (b.dim_erase_lt hi) x
      rw [max_eq_left he] at ha
      exact ⟨f, ⟨hf.axes.trans (erase_subset ..), hf.anchor.trans (erase_subset ..),
        hf.disjoint⟩, hm, ha.trans hN⟩
    · obtain ⟨f, hf, hm, hN⟩ := ih c (b.dim_erase_lt hi) (cshift {i} x)
      rw [max_eq_right he] at ha
      let g : Face := ⟨f.axes, f.anchor ∪ {i}⟩
      have hi' : i ∉ f.axes := fun he => notMem_erase _ _ (hf.axes he)
      refine ⟨g, ⟨hf.axes.trans (erase_subset ..),
        union_subset (hf.anchor.trans (erase_subset ..)) (singleton_subset_iff.mpr hi),
        disjoint_union_right.mpr ⟨hf.disjoint, disjoint_singleton_right.mpr hi'⟩⟩,
        hm, (ha.trans hN).trans ?_⟩
      refine ((f.box c).N_congr ?_).le
      intro a _
      change vertex (_ ∪ {i}) x = vertex _ x
      simp only [g, Face.map, union_assoc]

/-- To bound the norm it's enough to test all tiny faces. This doesn't
require standard dimensions; just that loss constants can absorb powers
at the dimension of the box. -/
theorem cube_of_tiny {x : HC E}
    (hd : b.PowClosed c.dim)
    (h : ∀ f : Hy Face, Ev (f.In c.axes) → (f.box c).mesh ≺[b] 1 →
      (f.box c).N (f.pull x) ≲[b] A) :
    c.N x ≲[b] A := by
  apply Budget.Bound.of_tiny_mul_pow hd
  intro t ht hp
  have ht1 : Ev (t ≤ 1) := by ugrow [ht]
  obtain ⟨f, hf⟩ := ev_exists'.mp ((hp.and ht1).mono fun p =>
    c.exists_face_mesh x p.1 p.2)
  refine Budget.Bound.trans
    (.of_le (hp.mono fun hp => mul_nonneg (c.N_nonneg _) (pow_nonneg hp.le _)) hf.right.right)
    (h f hf.left ?_)
  ugrow [hf.right.left, show Ev (0 ≤ (f.box c).mesh) from .of_forall (Box.mesh_nonneg _), ht]

end

/-! ## Internal affine bounds -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Hy (Set E)} {f : Hy (E → F)} {x : HC E} {y : Hy E}

omit [NormedSpace ℝ E] in
private theorem affine_uniform (p : Hy (ℕ → Prop))
    (h : ∀ (c : Hy Box) (x : HC E),
      Ev (p c.dim) → c.mesh ≺[b] 1 → Ev (c.Aff R x) → Ev (c.At (x ∈ s)) →
      ‖c.coeff c.axes (f x)‖ ≲[b] A) :
    ∃ (M η : Hy ℝ), M ≲[b] A ∧ Ev (0 ≤ M) ∧ Ev (0 < η) ∧
      Ev (∀ c : Box, p c.dim → c.mesh ≤ η → ∀ x : Cu E,
        c.Aff R x → c.At (x ∈ s) → ‖cdif c.axes (f x)‖ ≤ M * c.step c.axes) := by
  obtain ⟨η, hη, hp⟩ := b.exists_eps
  have hu := b.uniform
    (fun v : Box × (Cu E) =>
      p v.1.dim ∧ v.1.mesh ≤ η ∧ v.1.Aff R v.2 ∧ v.1.At (v.2 ∈ s))
    (fun v => ‖v.1.coeff v.1.axes (f v.2)‖) (fun _ => A)
  obtain ⟨C, hC, hpos, hb⟩ := hu fun v hv => h v.1 v.2 hv.left
    (fun g => hη (g.trans (.of_le (.of_forall (Box.mesh_nonneg _)) hv.right.left)))
    hv.right.right.left hv.right.right.right
  refine ⟨C*|A|, η, (b.bound_one.mpr hC).mul_left (.abs .rfl),
    hpos.mono fun _ => by positivity, hp, ?_⟩
  filter_upwards [hb] with i hb c hc hm x ha hx
  rw [← div_le_iff₀ (c.step_pos _), ← Box.norm_coeff]
  exact (le_abs_self _).trans (hb (c, x) ⟨hc, hm, ha, hx⟩)

omit [NormedSpace ℝ E] in
theorem axBound_uniform
    (h : ∀ (c : Hy Box) (x : HC E),
      Ev (c.dim ≤ k) → c.mesh ≺[b] 1 → Ev (c.Aff R x) → Ev (c.At (x ∈ s)) →
      ‖c.coeff c.axes (f x)‖ ≲[b] A) :
    ∃ (M η : Hy ℝ), M ≲[b] A ∧ Ev (0 ≤ M) ∧ Ev (0 < η) ∧
      Ev (AxBound k s R η (fun _ => M) f) :=
  affine_uniform (· ≤ k) h

omit [NormedSpace ℝ E] in
theorem axTop_uniform
    (h : ∀ (c : Hy Box) (x : HC E),
      Ev (c.dim = k) → c.mesh ≺[b] 1 → Ev (c.Aff R x) → Ev (c.At (x ∈ s)) →
      ‖c.coeff c.axes (f x)‖ ≲[b] A) :
    ∃ (M η : Hy ℝ), M ≲[b] A ∧ Ev (0 ≤ M) ∧ Ev (0 < η) ∧
      Ev (AxTop k s R η M f) :=
  affine_uniform (· = k) h

/-! ## From affine bounds to jets -/

section

variable {s : Set E} {f : E → F} {k j : ℕ} {η M : ℝ} {x : E}

theorem AxBound.jnorm_le (h : AxBound k s 1 η (fun _ => M) f)
    (hp : 0 < η) (hs : s ∈ 𝓝 x)
    (hf : ContDiffAt ℝ j f x) (hj : j ≤ k) :
    jnorm j f x ≤ M := by
  obtain ⟨t, ht, ho, hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hs (hf.eventually (by simp)))
  have cd : ContDiffOn ℝ j f t := fun y hy =>
    (show ContDiffAt ℝ j f y from (ht hy).2).contDiffWithinAt
  refine jnorm_le_iff.mpr fun i hi => ?_
  have hi' := (h.mono (ht.trans Set.inter_subset_left)).deriv_le_of_contDiffOn
    zero_lt_one hp (Or.inl ho) (cd.of_le (Nat.cast_le.mpr hi)) (hi.trans hj) hx
  rwa [iteratedFDerivWithin_of_isOpen _ ho hx, one_pow, div_one] at hi'

end

theorem jet_of_affine_cd (hs : Ev (s ∈ 𝓝 y))
    (h : ∀ (c : Hy Box) (x : HC E),
      Ev (c.dim ≤ k) → c.mesh ≺[b] 1 → Ev (c.Aff 1 x) → Ev (c.At (x ∈ s)) →
      ‖c.coeff c.axes (f x)‖ ≲[b] A)
    (hf : Ev (ContDiffAt ℝ j f y)) (hj : Ev (j ≤ k)) :
    JetAt b j A f y := by
  obtain ⟨M, η, hM, _, hp, hf'⟩ := axBound_uniform h
  refine .of_bound hM ?_
  filter_upwards [hs, hf, hj, hp, hf'] with i hs hf hj hp ha
  exact ⟨hf, ha.jnorm_le hp hs hf hj⟩

/-- Regularity from affine bounds in a neighbourhood. -/
theorem jet_of_affine_on [CompleteSpace F] (hs : Ev (s ∈ 𝓝 y))
    (h : ∀ (c : Hy Box) (x : HC E),
      Ev (c.dim ≤ k) → c.mesh ≺[b] 1 → Ev (c.Aff 1 x) → Ev (c.At (x ∈ s)) →
      ‖c.coeff c.axes (f x)‖ ≲[b] A)
    (hj : Ev (j < k)) :
    JetAt b j A f y := by
  obtain ⟨M, η, hM, _, hp, hf⟩ := axBound_uniform h
  refine .of_bound hM ?_
  filter_upwards [hs, hj, hp, hf] with i hs hj hp ha
  have cd := ((ha.mono interior_subset).contDiffOn zero_lt_one hp
    (Or.inl isOpen_interior) hj).contDiffAt (interior_mem_nhds.mpr hs)
  exact ⟨cd, ha.jnorm_le hp hs cd hj.le⟩

/-- Regularity from affine bounds on a halo of any (nonzero) radius. -/
theorem jet_of_affine_halo [CompleteSpace F] (hR : Ev (R ≠ 0))
    (h : ∀ (c : Hy Box) (x : HC E),
      Ev (c.dim ≤ k) → c.mesh ≺[b] 1 → Ev (c.Aff 1 x) →
      (∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R) →
      ‖c.coeff c.axes (f x)‖ ≲[b] A)
    (hj : Ev (j < k)) :
    JetAt b j A f y := by
  obtain ⟨t, ht, hp⟩ := b.exists_eps
  let r : Hy ℝ := t * |R|
  have hr : r ≺[b] R := by unfold r; ugrow [ht, hR]
  have rp : Ev (0 < r) := by unfold r; ugrow [hp, hR]
  refine jet_of_affine_on (rp.mono fun p => ball_mem_nhds y p)
    (fun c x hd hm hc hx => h c x hd hm hc ?_) hj
  intro a ha
  have hz : Ev (‖vertex a x - y‖ < r) := by
    filter_upwards [hx, ha] with i hx ha
    exact mem_ball_iff_norm.mp (hx.vertex ha)
  ugrow [hz, hr]

/-! ## From jets to cube bounds on a convex set -/

section

open Finset

private theorem exp_sum {N : ℕ} {g : ℕ → ℝ} {s : Finset ℕ} {M : ℝ}
    (hs : s ⊆ range N) (hM : 0 ≤ M) (h : ∀ j ∈ s, g j ≤ M) :
    ∑ j ∈ s, g j / j.factorial ≤ M * Real.exp 1 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg zero_le_one N) hM)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  exact sum_le_sum fun j hj => by
    rw [one_pow, mul_one_div]
    exact div_le_div_of_nonneg_right (h j hj) (by positivity)

variable {s t : Set E} {f : E → F} {x : Cu E} {M : ℝ}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem osc_zero (b : Box) (he : b.osc x ≤ 0) (f : E → F) :
    b.osc (f x) = 0 := by
  refine Eq.trans (b.osc_congr ?_) (b.osc_const (f (vertex ∅ x)))
  intro a ha
  exact congrArg f (sub_eq_zero.mp (norm_le_zero_iff.mp ((b.vertex_sub_le ha x).trans he)))

theorem Box.osc_le_exp (b : Box) (hM : 0 ≤ M)
    (hs : Convex ℝ s) (hst : s ⊆ t) (hu : UniqueDiffOn ℝ t)
    (hf : ∀ z ∈ s, ContDiffWithinAt ℝ b.dim f t z)
    (h : ∀ z ∈ s, ∀ j ∈ Icc 1 b.dim,
      ‖iteratedFDerivWithin ℝ j f t z‖ * b.osc x ^ j ≤ M)
    (hx : b.At (x ∈ s)) :
    b.osc (f x) ≤ M * Real.exp 1 := by
  rcases lt_or_ge 0 (b.osc x) with hp|he
  · refine (b.osc_le_of_contDiffWithinAt (M := fun j => M / b.osc x ^ j)
      hs hst hu hf
      (fun j hj hj' z hz => (le_div_iff₀ (pow_pos hp _)).mpr
        (h z hz j (mem_Icc.mpr ⟨hj, hj'⟩))) hx).trans ?_
    exact exp_sum
      (fun _ hj => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)) hM
      (fun _ _ => (div_mul_cancel₀ M (pow_pos hp _).ne').le)
  · rw [osc_zero b he]
    positivity

end

variable {t : Hy (Set E)}

theorem osc_of_iterWithin
    (hs : Ev (Convex ℝ s)) (hst : Ev (s ⊆ t)) (hu : Ev (UniqueDiffOn ℝ t))
    (hf : ∀ z : Hy E, Ev (z ∈ s) → Ev (ContDiffWithinAt ℝ c.dim f t z))
    (h : ∀ z : Hy E, Ev (z ∈ s) → ∀ j : Hy ℕ, Ev (j ∈ Finset.Icc 1 c.dim) →
      ‖iteratedFDerivWithin ℝ j f t z‖ * c.osc x ^ j ≲[b] A)
    (hx : Ev (c.At (x ∈ s))) :
    c.osc (f x) ≲[b] A := by
  obtain ⟨M, hM, hp, hm⟩ := b.uniform
    (fun v : E × ℕ => v.1 ∈ s ∧ v.2 ∈ Finset.Icc 1 c.dim)
    (fun v => ‖iteratedFDerivWithin ℝ v.2 f t v.1‖ * c.osc x ^ v.2)
    (fun _ => A) (fun _ hv => h _ hv.left _ hv.right)
  have cd : Ev (∀ z ∈ s, ContDiffWithinAt ℝ c.dim f t z) :=
    ev_forall.mpr fun z => ev_imp.mpr (hf z)
  refine Budget.Bound.trans (.of_le (.of_forall (Box.osc_nonneg ..)) ?_)
    (((b.bound_one.mpr hM).mul_left (.abs .rfl)).mul_right (.const (Real.exp 1)))
  filter_upwards [hs, hst, hu, hp, hm, cd, hx] with i hs ht hu hp hm cd hx
  exact c.osc_le_exp (by positivity) hs ht hu cd
    (fun z hz j hj => (le_abs_self _).trans (hm (z, j) ⟨hz, hj⟩)) hx

theorem cube_of_iterWithin
    (hs : Ev (Convex ℝ s)) (hst : Ev (s ⊆ t)) (hu : Ev (UniqueDiffOn ℝ t))
    (hf : ∀ z : Hy E, Ev (z ∈ s) → Ev (ContDiffWithinAt ℝ c.dim f t z))
    (h : ∀ z : Hy E, Ev (z ∈ s) → ∀ j : Hy ℕ, Ev (j ≤ c.dim) →
      ‖iteratedFDerivWithin ℝ j f t z‖ * c.osc x ^ j ≲[b] A)
    (hx : Ev (c.At (x ∈ s))) :
    c.N (f x) ≲[b] A := by
  simp only [Box.N_eq]
  refine .add ?_ (osc_of_iterWithin hs hst hu hf
    (fun z hz j hj => h z hz j (hj.mono fun p => (Finset.mem_Icc.mp p).2)) hx)
  have hz := h (vertex ∅ x) (hx.mono fun p => p.vertex (Finset.empty_subset _))
    0 (.of_forall (Nat.zero_le _))
  change ‖f (vertex ∅ x)‖ ≲[b] A
  simpa only [pow_zero, mul_one, norm_iteratedFDerivWithin_zero] using hz

theorem osc_of_iter_on
    (hs : Ev (Convex ℝ s))
    (hf : ∀ z : Hy E, Ev (z ∈ s) → Ev (ContDiffAt ℝ c.dim f z))
    (h : ∀ z : Hy E, Ev (z ∈ s) → ∀ j : Hy ℕ, Ev (j ∈ Finset.Icc 1 c.dim) →
      ‖iteratedFDeriv ℝ j f z‖ * c.osc x ^ j ≲[b] A)
    (hx : Ev (c.At (x ∈ s))) :
    c.osc (f x) ≲[b] A := by
  refine osc_of_iterWithin hs (.of_forall (fun [UIdx] => Set.subset_univ _))
    (.of_forall (fun [UIdx] => uniqueDiffOn_univ)) ?_ ?_ hx
  · simpa only [contDiffWithinAt_univ] using hf
  · simpa only [iteratedFDerivWithin_univ] using h

theorem cube_of_iter_on
    (hs : Ev (Convex ℝ s))
    (hf : ∀ z : Hy E, Ev (z ∈ s) → Ev (ContDiffAt ℝ c.dim f z))
    (h : ∀ z : Hy E, Ev (z ∈ s) → ∀ j : Hy ℕ, Ev (j ≤ c.dim) →
      ‖iteratedFDeriv ℝ j f z‖ * c.osc x ^ j ≲[b] A)
    (hx : Ev (c.At (x ∈ s))) :
    c.N (f x) ≲[b] A := by
  refine cube_of_iterWithin hs (.of_forall (fun [UIdx] => Set.subset_univ _))
    (.of_forall (fun [UIdx] => uniqueDiffOn_univ)) ?_ ?_ hx
  · simpa only [contDiffWithinAt_univ] using hf
  · simpa only [iteratedFDerivWithin_univ] using h

theorem cube_of_jet_on (hs : Ev (Convex ℝ s))
    (hf : ∀ z : Hy E, Ev (z ∈ s) → JetAt b k A f z)
    (hk : b.PowClosed k) (hd : Ev (c.dim ≤ k))
    (hx : Ev (c.At (x ∈ s))) (ho : c.osc x ≲[b] 1) :
    c.N (f x) ≲[b] A :=
  cube_of_iter_on hs (fun z hz => ((hf z hz).of_le hd).cd)
    (fun z hz _ hj => (((hf z hz).of_le hd).iter hj).mul_right
      (((hk.of_le hd).of_le hj) ho)) hx

theorem osc_of_jet_on (hs : Ev (Convex ℝ s))
    (hf : ∀ z : Hy E, Ev (z ∈ s) → JetAt b k A f z)
    (hk : b.PowClosed k) (hd : Ev (c.dim ≤ k))
    (hx : Ev (c.At (x ∈ s))) (ho : c.osc x ≲[b] 1) :
    c.osc (f x) ≲[b] A * c.osc x := by
  refine osc_of_iter_on hs (fun z hz => ((hf z hz).of_le hd).cd) ?_ hx
  intro z hz j hj
  have hjd : Ev (j ≤ c.dim) := hj.mono fun p => (Finset.mem_Icc.mp p).2
  refine (((hf z hz).of_le hd).iter hjd).mul ?_
  have hp : b.PowClosed (j-1) :=
    ((hk.of_le hd).of_le hjd).of_le (.of_forall (Nat.sub_le ..))
  refine Budget.Bound.trans (.of_ev_eq ?_) ((hp ho).mul_left .rfl)
  filter_upwards [hj] with i hj
  rw [← pow_succ, Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]

/-! ## Localization -/

omit [NormedSpace ℝ E] in
theorem exists_ball_of_halo
    (hx : ∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R) :
    ∃ r : Hy ℝ, r ≺[b] R ∧ Ev (c.At (x ∈ ball y r)) := by
  have hR := (hx ∅ (.of_forall (fun [UIdx] => Finset.empty_subset _))).nz
  obtain ⟨t, ht, hp, h⟩ := b.uniform_little (· ⊆ c.axes) (fun a => ‖vertex a x - y‖)
    (fun _ => R) (fun a ha => (hx a ha).little)
  refine ⟨2 * (t * |R|), by ugrow [ht, hR], ?_⟩
  filter_upwards [hp, hR, h] with i hp hR h
  refine onCube_iff.mpr fun a ha =>
    mem_ball_iff_norm.mpr (((le_abs_self _).trans (h a ha)).trans_lt ?_)
  exact lt_mul_of_one_lt_left (by positivity) one_lt_two

omit [NormedSpace ℝ E] in
private theorem halo_of_ball {r : Hy ℝ} (hr : r ≺[b] R)
    {z : Hy E} (hz : Ev (z ∈ ball y r)) :
    ‖z-y‖ ≺[b] R := by
  ugrow [hr, show Ev (‖z-y‖ < r) from hz.mono mem_ball_iff_norm.mp]

theorem cube_of_jet_halo
    (hf : ∀ z : Hy E, ‖z-y‖ ≺[b] R → JetAt b k A f z)
    (hk : b.PowClosed k) (hd : Ev (c.dim ≤ k))
    (hx : ∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R)
    (ho : c.osc x ≲[b] 1) :
    c.N (f x) ≲[b] A := by
  obtain ⟨r, hr, h⟩ := exists_ball_of_halo hx
  exact cube_of_jet_on (.of_forall (fun [UIdx] => convex_ball ..))
    (fun z hz => hf z (halo_of_ball hr hz)) hk hd h ho

theorem osc_of_jet_halo
    (hf : ∀ z : Hy E, ‖z-y‖ ≺[b] R → JetAt b k A f z)
    (hk : b.PowClosed k) (hd : Ev (c.dim ≤ k))
    (hx : ∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R)
    (ho : c.osc x ≲[b] 1) :
    c.osc (f x) ≲[b] A * c.osc x := by
  obtain ⟨r, hr, h⟩ := exists_ball_of_halo hx
  exact osc_of_jet_on (.of_forall (fun [UIdx] => convex_ball ..))
    (fun z hz => hf z (halo_of_ball hr hz)) hk hd h ho

omit [NormedSpace ℝ E] in
theorem vertex_halo_of_mesh
    (hm : c.mesh ≺[b] 1) (ho : c.osc x ≲[b] 1)
    (hx : ‖vertex ∅ x - y‖ ≺[b] 1)
    (a : Hy (Finset ℕ)) (ha : Ev (a ⊆ c.axes)) :
    ‖vertex a x - y‖ ≺[b] 1 := by
  have h : Ev (‖vertex a x - y‖ ≤ c.mesh * c.osc x + ‖vertex ∅ x - y‖) := by
    filter_upwards [ha] with i ha
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
      (add_le_add (c.vertex_sub_le_mesh_osc ha x) le_rfl)
  ugrow [h, hm, ho, hx]

/-- No convexity needed: jet bounds near the vertices suffice. -/
theorem cube_of_jet_near
    (hf : ∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) →
      ∀ z : Hy E, ‖z - vertex a x‖ ≺[b] 1 → JetAt b k A f z)
    (hk : b.PowClosed k) (hd : Ev (c.dim ≤ k))
    (ho : c.osc x ≲[b] 1) :
    c.N (f x) ≲[b] A := by
  apply cube_of_tiny (hk.of_le hd)
  intro g hg hm
  have h : (g.box c).osc (g.pull x) ≲[b] 1 :=
    .trans (.of_le (.of_forall (Box.osc_nonneg ..)) (hg.mono fun h => h.osc_le x)) ho
  have hd' : Ev ((g.box c).dim ≤ k) := by
    filter_upwards [hg, hd] with i hg hd
    exact (Finset.card_le_card hg.axes).trans hd
  change (g.box c).N (f (g.pull x)) ≲[b] A
  refine cube_of_jet_halo (hf (g.map ∅) (hg.mono fun h => h.map _)) hk hd'
    (vertex_halo_of_mesh hm h ?_) h
  simp only [Face.vertex_pull, sub_self, norm_zero]
  ugrow []

theorem osc_of_jet_near
    (hf : ∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) →
      ∀ z : Hy E, ‖z - vertex a x‖ ≺[b] 1 → JetAt b k A f z)
    (hk : b.PowClosed k) (hd : Ev (c.dim ≤ k))
    (ho : c.osc x ≲[b] 1) :
    c.osc (f x) ≲[b] A * c.osc x := by
  by_cases h : 1 ≲[b] c.osc x
  · refine Budget.Bound.trans (.of_le (.of_forall (Box.osc_nonneg ..))
      (.of_forall (Box.osc_le_N ..))) ((cube_of_jet_near hf hk hd ho).trans ?_)
    ugrow [h]
  · refine osc_of_jet_halo (hf ∅ (.of_forall (fun [UIdx] => Finset.empty_subset _)))
      hk hd ?_ ho
    intro a ha
    have h' : Ev (‖vertex a x - vertex ∅ x‖ ≤ c.osc x) :=
      ha.mono fun h => c.vertex_sub_le h x
    ugrow [h', h]

private theorem near_compact_aux {K : Set E} {w : Hy E} {f : E → F} {n : ℕ}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ n f x)
    (hy : Ev (y ∈ K)) (hw : ‖w-y‖ ≺[b] 1) :
    JetAt b n 1 f w := by
  obtain ⟨z, hz, ht⟩ := hK.ultrafilter_le_nhds (ultra.map @y)
    (le_principal_iff.mpr hy)
  have ht' : Tendsto (@y) uf (𝓝 z) := ht
  have hs : Tendsto (fun i => @w i - @y i) uf (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    simpa only [Ev, dist_zero_right, abs_norm, abs_one, mul_one] using hw.strict.lt_mul hε
  refine JetAt.of_near (hf z hz) ?_
  change Tendsto (@w) uf (𝓝 z)
  simpa only [sub_add_cancel, zero_add] using hs.add ht'

theorem cube_of_contDiffAt {K : Set E} {f : E → F} {n : ℕ}
    (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ n f z)
    (hd : Ev (c.dim ≤ n))
    (hx : Ev (c.At (x ∈ K))) (ho : c.osc x ≲[b] 1) :
    c.N (f x) ≲[b] 1 :=
  cube_of_jet_near
    (fun _ ha _ => near_compact_aux hK hf ((hx.and ha).mono fun p => p.1.vertex p.2))
    (.const n) hd ho

theorem osc_of_contDiffAt {K : Set E} {f : E → F} {n : ℕ}
    (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ n f z)
    (hd : Ev (c.dim ≤ n))
    (hx : Ev (c.At (x ∈ K))) (ho : c.osc x ≲[b] 1) :
    c.osc (f x) ≲[b] c.osc x := by
  simpa only [one_mul] using osc_of_jet_near (f := f) (x := x)
    (fun _ ha _ => near_compact_aux hK hf ((hx.and ha).mono fun p => p.1.vertex p.2))
    (.const n) hd ho

/-! ## Affine tests suffice through the same order -/

section

variable [CompleteSpace F]

section

variable {s : Set E} {f : E → F} {x : Cu E} {M r η : ℝ}

theorem Box.N_le_exp (b : Box)
    (hs : Convex ℝ s) (hu : CubeDomain s)
    (hr : 0 < r) (hη : 0 < η)
    (h : AxBound b.dim s r η (fun _ => M) f)
    (hx : b.At (x ∈ s)) :
    b.N (f x) ≤ M * (max 1 (b.osc x / r)) ^ b.dim * Real.exp 1 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.norm_le hη.le (hx.vertex (Finset.empty_subset _)))
  refine (b.N_le_of_axBound hs hu hr hη h hx).trans
    (exp_sum Finset.Subset.rfl (by positivity) ?_)
  intro j hj
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (div_nonneg (b.osc_nonneg _) hr.le) (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))) hM

end

theorem cube_of_affine_on (hs : Ev (Convex ℝ s)) (hu : Ev (CubeDomain s))
    (hr : Ev (0 < R))
    (h : ∀ (c : Hy Box) (x : HC E),
      Ev (c.dim ≤ k) → c.mesh ≺[b] 1 → Ev (c.Aff R x) → Ev (c.At (x ∈ s)) →
      ‖c.coeff c.axes (f x)‖ ≲[b] A)
    (hk : b.PowClosed k) (hd : Ev (c.dim ≤ k))
    (hx : Ev (c.At (x ∈ s))) (ho : c.osc x ≲[b] R) :
    c.N (f x) ≲[b] A := by
  obtain ⟨M, η, hM, _, hp, hf⟩ := axBound_uniform h
  have hb : max 1 (c.osc x / R) ≲[b] 1 := .max .rfl (by ugrow [ho])
  refine Budget.Bound.trans (.of_le (.of_forall (Box.N_nonneg ..)) ?_)
    ((hM.mul_right ((hk.of_le hd) hb)).mul_right (.const (Real.exp 1)))
  filter_upwards [hs, hu, hr, hp, hf, hd, hx] with i hs hu hr hp hf hd hx
  exact c.N_le_exp hs hu hr hp (hf.of_le hd) hx

theorem cube_of_affine_halo (hr : Ev (0 < D))
    (h : ∀ (c : Hy Box) (x : HC E),
      Ev (c.dim ≤ k) → c.mesh ≺[b] 1 → Ev (c.Aff D x) →
      (∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R) →
      ‖c.coeff c.axes (f x)‖ ≲[b] A)
    (hk : b.PowClosed k) (hd : Ev (c.dim ≤ k))
    (hx : ∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R)
    (ho : c.osc x ≲[b] D) :
    c.N (f x) ≲[b] A := by
  obtain ⟨r, hb, hx'⟩ := exists_ball_of_halo hx
  exact cube_of_affine_on (.of_forall (fun [UIdx] => convex_ball ..))
    (.of_forall (Or.inl isOpen_ball)) hr
    (fun c x hd hm hc hx => h c x hd hm hc fun a ha =>
      halo_of_ball hb ((hx.and ha).mono fun p => p.1.vertex p.2))
    hk hd hx' ho

end

/-! ## Equivalences through all standard orders -/

omit [NormedSpace ℝ E] in
theorem osc_affine
    (hd : ↑c.dim ≲[b] 1)
    (ha : Ev (c.Aff R x)) :
    c.osc x ≲[b] R :=
  .trans (.of_le (.of_forall (Box.osc_nonneg ..)) (ha.mono fun h => h.osc_le))
    (hd.mul_left .rfl)

omit [NormedSpace ℝ E] in
theorem osc_affine_std
    (hd : Std 0 c.dim)
    (ha : Ev (c.Aff R x)) :
    c.osc x ≲[b] R := by
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  exact osc_affine ((Budget.PowClosed.const n).of_le (hn.mono Eq.le)).cast ha

theorem Budget.Bound.coeff_of_N {x : HC E} (h : c.N x ≲[b] A)
    {a : Hy (Finset ℕ)} (ha : Ev (a ⊆ c.axes)) :
    ‖c.coeff a x‖ ≲[b] A :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (ha.mono fun h => c.coeff_le h x)) h

theorem Budget.Bound.top_coeff {x : HC E} (h : c.N x ≲[b] A) :
    ‖c.coeff c.axes x‖ ≲[b] A :=
  h.coeff_of_N (.of_forall (fun [UIdx] => Finset.Subset.rfl))

theorem cube_of_all_on (hs : Ev (Convex ℝ s))
    (hf : ∀ y : Hy E, Ev (y ∈ s) → AllJetAt b A f y)
    (hd : Std 0 c.dim)
    (hx : Ev (c.At (x ∈ s)))
    (ho : c.osc x ≲[b] 1) :
    c.N (f x) ≲[b] A := by
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  exact cube_of_jet_on hs (fun y hy => hf y hy n)
    (.const n) (hn.mono Eq.le) hx ho

theorem cube_of_all_halo
    (hf : ∀ z : Hy E, ‖z-y‖ ≺[b] R → AllJetAt b A f z)
    (hd : Std 0 c.dim)
    (hx : ∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R)
    (ho : c.osc x ≲[b] 1) :
    c.N (f x) ≲[b] A := by
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  exact cube_of_jet_halo (fun z hz => hf z hz n)
    (.const n) (hn.mono Eq.le) hx ho

variable [CompleteSpace F]

theorem allJetAt_iff_affine_on (hs : Ev (IsOpen s)) (hc : Ev (Convex ℝ s)) :
    (∀ y : Hy E, Ev (y ∈ s) → AllJetAt b A f y) ↔
      ∀ (c : Hy Box) (x : HC E),
        Std 0 c.dim → c.mesh ≺[b] 1 → Ev (c.Aff 1 x) → Ev (c.At (x ∈ s)) →
        ‖c.coeff c.axes (f x)‖ ≲[b] A := by
  constructor
  · intro hf c x hd _ ha hx
    exact (cube_of_all_on hc hf hd hx (osc_affine_std hd ha)).top_coeff
  · intro h y hy j
    exact jet_of_affine_on ((hs.and hy).mono fun p => p.1.mem_nhds p.2)
      (fun c x hd => h c x ((Std.const (j+1)).of_le hd))
      (.of_forall (Nat.lt_succ_self _))

theorem allJetAt_iff_cube_on (hs : Ev (IsOpen s)) (hc : Ev (Convex ℝ s)) :
    (∀ y : Hy E, Ev (y ∈ s) → AllJetAt b A f y) ↔
      ∀ (c : Hy Box) (x : HC E),
        Std 0 c.dim → Ev (c.At (x ∈ s)) → c.osc x ≲[b] 1 →
        c.N (f x) ≲[b] A :=
  ⟨fun h _ _ => cube_of_all_on hc h, fun h =>
    (allJetAt_iff_affine_on hs hc).mpr fun c x hd _ ha hx =>
      (h c x hd hx (osc_affine_std hd ha)).top_coeff⟩

theorem allJetAt_iff_affine_halo :
    (∀ z : Hy E, ‖z-y‖ ≺[b] R → AllJetAt b A f z) ↔
      ∀ (c : Hy Box) (x : HC E),
        Std 0 c.dim → c.mesh ≺[b] 1 → Ev (c.Aff 1 x) →
        (∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R) →
        ‖c.coeff c.axes (f x)‖ ≲[b] A := by
  constructor
  · intro hf c x hd _ ha hx
    exact (cube_of_all_halo hf hd hx (osc_affine_std hd ha)).top_coeff
  · intro h z hz j
    refine jet_of_affine_halo (k := j+1) hz.nz
      (fun c x hd hm ha hx => h c x ((Std.const _).of_le hd) hm ha ?_)
      (.of_forall (Nat.lt_succ_self _))
    intro a hax
    have : Ev (‖vertex a x - y‖ ≤ ‖vertex a x - z‖ + ‖z-y‖) :=
      .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
    ugrow [this, hz, hx a hax]

theorem allJetAt_iff_cube_halo :
    (∀ z : Hy E, ‖z-y‖ ≺[b] R → AllJetAt b A f z) ↔
      ∀ (c : Hy Box) (x : HC E),
        Std 0 c.dim →
        (∀ a : Hy (Finset ℕ), Ev (a ⊆ c.axes) → ‖vertex a x - y‖ ≺[b] R) →
        c.osc x ≲[b] 1 → c.N (f x) ≲[b] A :=
  ⟨fun h _ _ => cube_of_all_halo h, fun h =>
    allJetAt_iff_affine_halo.mpr fun c x hd _ ha hx =>
      (h c x hd hx (osc_affine_std hd ha)).top_coeff⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
