module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Masks and localization on the cylinder

Finite overlap of dyadic tiles away from zero, smooth cutoffs, periodic
wrapping, algebra and regularity of the look/patch operators, and the
quadratic partition. The sums in patching are locally finite; we often
use `finsum` notation, needing no topology on the family. As in the
manuscript Zb and Ma2, fields on long periods can thus be analyzed on
fixed-size tori.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Micro _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology FastInstances

variable {n : ℕ} {x : V n} {E F : Type*} {k : ℕ∞ω}

/-! ## Compact sets of scales -/

theorem tile_continuous_dy (j : ℤ) : Continuous (dy (n := n) j) :=
  (contDiff_dy (m := 0) j).continuous

theorem tile_subset_band {K : Set (V n)} (hK : IsCompact K) (h₀ : 0 ∉ K) :
    ∃ a b, K ⊆ band a b := by
  have h (x) (hx : x ∈ K) : x ≠ 0 := ne_of_mem_of_not_mem hx h₀
  have hc := hK.image_of_continuousOn fun x hx =>
    (contDiffAt_ell (m := 0) (h x hx)).continuousAt.continuousWithinAt
  obtain ⟨a, ha⟩ := hc.bddBelow
  obtain ⟨b, hb⟩ := hc.bddAbove
  exact ⟨a, b, fun _ hx => ⟨h _ hx, ha (mem_image_of_mem _ hx), hb (mem_image_of_mem _ hx)⟩⟩

theorem tile_shift_bound {a b c d : ℝ} {j : ℤ} (hx : x ∈ band a b)
    (hy : dy (-j) x ∈ band c d) :
    shift j ∈ Icc (a - d) (b - c) := by
  have he : ell (dy (-j) x) = ell x - shift j := by
    rw [ell_dy hx.1, shift_neg, sub_eq_add_neg]
  exact ⟨(sub_le_sub hx.2.1 hy.2.2).trans_eq (by rw [he, sub_sub_cancel]),
    (show shift j = ell x - ell (dy (-j) x) by rw [he, sub_sub_cancel]).trans_le
      (sub_le_sub hx.2.2 hy.2.1)⟩

theorem finite_shift_band (a b : ℝ) : {j : ℤ | shift j ∈ Icc a b}.Finite := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (finite_Icc ⌈a / Real.log 2⌉ ⌊b / Real.log 2⌋).subset fun _ hj =>
    ⟨Int.ceil_le.mpr ((div_le_iff₀ hp).mpr hj.1), Int.le_floor.mpr ((le_div_iff₀ hp).mpr hj.2)⟩

theorem tile_overlaps {K L : Set (V n)} (hK : IsCompact K) (hK₀ : 0 ∉ K)
    (hL : IsCompact L) (hL₀ : 0 ∉ L) :
    ∃ t : Finset ℤ, ∀ j : ℤ, ∀ x ∈ K, dy (-j) x ∈ L → j ∈ t := by
  obtain ⟨a, b, h⟩ := tile_subset_band hK hK₀
  obtain ⟨c, d, h'⟩ := tile_subset_band hL hL₀
  exact ⟨(finite_shift_band (a - d) (b - c)).toFinset, fun _ _ hx hy =>
    (Set.Finite.mem_toFinset _).mpr (tile_shift_bound (h hx) (h' hy))⟩

theorem tile_nhds (hx : x ≠ 0) : ∃ K ∈ 𝓝 x, IsCompact K ∧ (0 : V n) ∉ K := by
  obtain ⟨K, hc, hn, hs⟩ := exists_compact_subset
    isClosed_singleton.isOpen_compl hx
  exact ⟨K, mem_interior_iff_mem_nhds.mp hn, hc, fun h => hs h rfl⟩

/-! ## Fields of annular support and masks -/

namespace Annular

section

variable [Zero E] [Zero F] {f : V n → E} {g : V n → F}

theorem of_subset (hf : Annular f) (h : Function.support g ⊆ Function.support f) :
    Annular g := by
  obtain ⟨K, hc, h₀, hs⟩ := hf
  exact ⟨K, hc, h₀, h.trans hs⟩

theorem of_vanish (hf : Annular f) (h : ∀ x, f x = 0 → g x = 0) : Annular g :=
  hf.of_subset fun _ => mt (h _)

theorem compact (hf : Annular f) : HasCompactSupport f := by
  obtain ⟨K, hc, -, hs⟩ := hf
  exact hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hs hc.isClosed)

theorem off_zero (hf : Annular f) : (0 : V n) ∉ tsupport f := by
  obtain ⟨K, hc, h₀, hs⟩ := hf
  exact fun h => h₀ (closure_minimal hs hc.isClosed h)

theorem ev_zero (hf : Annular f) : f =ᶠ[𝓝 0] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp hf.off_zero

theorem at_zero (hf : Annular f) : f 0 = 0 :=
  hf.ev_zero.self_of_nhds

theorem band (hf : Annular f) : ∃ a b, tsupport f ⊆ band a b :=
  tile_subset_band hf.compact hf.off_zero

theorem overlaps (hf : Annular f) {K : Set (V n)} (hc : IsCompact K) (h₀ : 0 ∉ K) :
    ∃ t : Finset ℤ, ∀ j : ℤ, ∀ x ∈ K, f (dy (-j) x) ≠ 0 → j ∈ t := by
  obtain ⟨t, ht⟩ := tile_overlaps hc h₀ hf.compact hf.off_zero
  exact ⟨t, fun _ _ hx hy => ht _ _ hx (subset_tsupport f hy)⟩

theorem finite (hf : Annular f) (x : V n) : {j : ℤ | f (dy (-j) x) ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  obtain ⟨t, ht⟩ := hf.overlaps (K := {x}) isCompact_singleton (Ne.symm hx)
  exact t.finite_toSet.subset fun _ => ht _ _ rfl

protected theorem zero : Annular (0 : V n → E) :=
  ⟨∅, isCompact_empty, notMem_empty _, by simp⟩

end

section

variable [AddCommMonoid E] {f g : V n → E}

protected theorem add (hf : Annular f) (hg : Annular g) : Annular (f + g) := by
  obtain ⟨K, hc, h₀, hs⟩ := hf
  obtain ⟨L, hd, h₁, ht⟩ := hg
  exact ⟨_, hc.union hd, fun h => h.elim h₀ h₁,
    (Function.support_add ..).trans (union_subset_union hs ht)⟩

protected theorem sum {ι : Type*} {u : ι → V n → E} {t : Finset ι}
    (h : ∀ i ∈ t, Annular (u i)) : Annular (∑ i ∈ t, u i) :=
  Finset.sum_induction _ _ (fun _ _ => Annular.add) .zero h

variable [Module ℝ E]

theorem smul_left {u : V n → ℝ} (hu : Annular u) (f : V n → E) :
    Annular (u • f) :=
  hu.of_vanish fun x hx => show u x • f x = 0 by rw [hx, zero_smul]

protected theorem recenter (hf : Annular f) (j : ℤ) : Annular (recenter j f) := by
  obtain ⟨K, hc, h₀, hs⟩ := hf
  exact ⟨_, hc.image (tile_continuous_dy (-j)),
    fun ⟨_, hy, he⟩ => h₀ ((dy_eq_zero _).mp he ▸ hy),
    fun _ hx => ⟨_, hs hx, dy_neg_dy ..⟩⟩

end

end Annular

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V n → E}

theorem cnorm_congr {l : ℕ} (h : f =ᶠ[𝓝 x] g) : cnorm l f x = cnorm l g x := by
  have ht : Tendsto (fun y => rad x • y) (𝓝 (dir x)) (𝓝 x) := by
    have hc : Continuous (fun y : V n => rad x • y) := by fun_prop
    simpa only [rad_smul_dir] using hc.tendsto (dir x)
  exact jnorm_congr (ht.eventually h)

theorem Annular.smooth_off (hf : Annular f) (h : ∀ x, x ≠ 0 → ContDiffAt ℝ k f x) :
    ContDiff ℝ k f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq hf.ev_zero
  exact h x hx

theorem Annular.contDiff (hf : Annular f) (h : IsCd k f) : ContDiff ℝ k f :=
  hf.smooth_off fun _ => h.contDiffAt

theorem Annular.isCd (hf : Annular f) (h : ContDiff ℝ k f) : IsCd k f :=
  ⟨hf.at_zero, fun _ => h.contDiffAt⟩

theorem Annular.cd_mem {l : ℕ} (hf : Annular f) (h : IsCd l f) :
    (cdGauge l).mem f := by
  obtain ⟨C, hC, hb⟩ := h.bdd_cnorm hf.compact hf.off_zero
  refine ⟨C, h, hC, fun {y} _ => ?_⟩
  by_cases hy : y ∈ tsupport f
  · exact hb y hy
  rw [cnorm_congr (notMem_tsupport_iff_eventuallyEq.mp hy), cnorm_zero_fun]
  exact hC

theorem support_rpd (i : Fin n) (f : V n → E) :
    Function.support (rpd i f) ⊆ tsupport f := by
  intro x hx
  by_contra h
  exact hx ((rpd_congr i (notMem_tsupport_iff_eventuallyEq.mp h)).trans
    (congrFun (rpd_zero i) x))

protected theorem Annular.rpd (hf : Annular f) (i : Fin n) : Annular (rpd i f) :=
  ⟨_, hf.compact, hf.off_zero, support_rpd ..⟩

end

section

variable {η θ : V n → ℝ}

theorem tile_cutoff [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ᶠ x in 𝓝ˢ K, f x = 1) ∧ ∀ x, f x ∈ Icc 0 1 := by
  obtain ⟨L, hc, h₁, h₂⟩ := exists_compact_between hK hU h
  obtain ⟨f, he, hz, hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n := ⊤) hK.isClosed h₁
  have hs : tsupport f ⊆ L :=
    closure_minimal (fun x hx => of_not_not fun h' => hx (hz x h')) hc.isClosed
  exact ⟨f, f.contMDiff.contDiff, hc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans h₂, he, hb⟩

theorem exists_mask {K : Set (V n)} (hK : IsCompact K)
    (h : K ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1 / 4}) :
    ∃ η, Mask η ∧ (∀ᶠ x in 𝓝ˢ K, η x = 1) ∧ ∀ x, η x ∈ Icc 0 1 := by
  have ho : IsOpen {x : V n | x ≠ 0 ∧ ‖x‖ < 1 / 4} :=
    isClosed_singleton.isOpen_compl.inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨η, hd, hc, hs, he, hb⟩ := tile_cutoff hK ho h
  exact ⟨η, ⟨hd, _, hc, hs, subset_tsupport _⟩, he, hb⟩

namespace Mask

theorem annular (h : Mask η) : Annular η := by
  obtain ⟨K, hc, hs, hs'⟩ := h.compact
  exact ⟨K, hc, fun h₀ => (hs h₀).1 rfl, hs'⟩

theorem isCd (h : Mask η) : IsCd ∞ η := h.annular.isCd h.smooth

theorem at_zero (h : Mask η) : η 0 = 0 := h.annular.at_zero

theorem region (h : Mask η) : tsupport η ⊆ {x | x ≠ 0 ∧ ‖x‖ < 1 / 4} := by
  obtain ⟨K, hc, hs, hs'⟩ := h.compact
  exact (closure_minimal hs' hc.isClosed).trans hs

theorem short (h : Mask η) : Short η :=
  fun _ hx => (h.region (subset_tsupport η hx)).2.le

theorem enlarge (h : Mask η) :
    ∃ θ, Mask θ ∧ ∀ᶠ x in 𝓝ˢ (tsupport η), θ x = 1 := by
  obtain ⟨θ, hd, he, -⟩ := exists_mask h.annular.compact h.region
  exact ⟨θ, hd, he⟩

theorem of_subset (h : Mask η) (hs : Function.support θ ⊆ tsupport η)
    (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ θ x) : Mask θ :=
  ⟨(show Annular θ from ⟨_, h.annular.compact, h.annular.off_zero, hs⟩).smooth_off hd,
    _, h.annular.compact, h.region, hs⟩

theorem mul_off (h : Mask η) (hd : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ θ x) : Mask (η * θ) :=
  h.of_subset (fun _ hx => subset_tsupport η (left_ne_zero_of_mul hx))
    fun _ hx => h.smooth.contDiffAt.mul (hd _ hx)

protected theorem rpd (h : Mask η) (i : Fin n) : Mask (rpd i η) :=
  h.of_subset (support_rpd ..) fun _ hx => (h.isCd.rpd i (by simp)).contDiffAt hx

protected theorem pd (h : Mask η) (i : Fin n) : Mask (pd i η) := by
  refine h.of_subset ?_ fun _ _ => (h.smooth.pd i (by simp)).contDiffAt
  intro x hx
  by_contra h'
  exact hx (((notMem_tsupport_iff_eventuallyEq.mp h').pd_eq).trans pd_zero)

end Mask

end

/-! ## Periodic extension -/

private theorem grid_neg' (j : Λ n) : grid (-j) = -grid j :=
  funext fun _ => Int.cast_neg _

theorem wrap_grid (x : V n) (j : Λ n) : wrap (x + grid j) = wrap x := by
  funext i
  simp only [wrap, Pi.add_apply, Pi.sub_apply, grid,
    add_right_comm (x i) (j i : ℝ) ((1 : ℝ) / 2), Int.floor_add_intCast, Int.cast_add,
    add_sub_add_right_eq_sub]

theorem norm_wrap (x : V n) : ‖wrap x‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  change |x i - (⌊x i + 1 / 2⌋ : ℤ)| ≤ 1 / 2
  rw [abs_le]
  constructor
  · linarith [Int.floor_le (x i + 1 / 2)]
  · linarith [Int.lt_floor_add_one (x i + 1 / 2)]

theorem exists_wrap_grid (x : V n) : ∃ j : Λ n, x + grid j = wrap x :=
  ⟨-(fun i => ⌊x i + 1 / 2⌋), by rw [grid_neg', wrap, sub_eq_add_neg]⟩

private theorem grid_gap {j l : Λ n} (h : ‖grid j - grid l‖ < 1) : j = l := by
  funext i
  have hi := (norm_le_pi_norm (grid j - grid l) i).trans_lt h
  rw [Real.norm_eq_abs, Pi.sub_apply] at hi
  change |(j i : ℝ) - l i| < 1 at hi
  have hh : |j i - l i| < 1 := by exact_mod_cast hi
  rw [abs_lt] at hh
  omega

private theorem wrap_eq_of_gap (h : ‖wrap x‖ + ‖x‖ < 1) : wrap x = x := by
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  have hz : grid (n := n) 0 = 0 := funext fun _ => Int.cast_zero
  have h' : j = 0 := grid_gap (by
    rw [hz, sub_zero, show grid j = wrap x - x by rw [← hj, add_sub_cancel_left]]
    exact (norm_sub_le ..).trans_lt h)
  rw [← hj, h', hz, add_zero]

theorem wrap_eq (h : ‖x‖ < 1 / 2) : wrap x = x :=
  wrap_eq_of_gap ((add_lt_add_of_le_of_lt (norm_wrap x) h).trans_eq (add_halves _))

theorem tPer_wrapFun (f : V n → E) : TPer (wrapFun f) :=
  fun x j => congrArg f (wrap_grid x j)

theorem tPer_wrap {f : V n → E} (hf : TPer f) (x : V n) : f (wrap x) = f x := by
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  rw [← hj, hf]

theorem wrapFun_eq (f : V n → E) (h : ‖x‖ < 1 / 2) : wrapFun f x = f x :=
  congrArg f (wrap_eq h)

section

variable [Zero E] {f : V n → E}

theorem Short.of_vanish [Zero F] {g : V n → F} (hf : Short f)
    (h : ∀ x, f x = 0 → g x = 0) : Short g :=
  fun _ hx => hf (mt (h _) hx)

theorem Short.tsupp (hf : Short f) : tsupport f ⊆ Metric.closedBall 0 (1 / 4) :=
  closure_minimal (fun _ hx => mem_closedBall_zero_iff.mpr (hf hx)) Metric.isClosed_closedBall

theorem Short.compact (hf : Short f) : HasCompactSupport f :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hf.tsupp

/-- The periodic extension agrees on even a neighborhood of
the closed half cube, since the support is in the quarter cube. -/
theorem Short.wrap_eq (hf : Short f) (h : ‖x‖ < 3 / 4) : wrapFun f x = f x := by
  by_cases hx : f x = 0
  · by_contra h'
    have hw : f (wrap x) ≠ 0 := fun he => h' (he.trans hx.symm)
    have e := wrap_eq_of_gap ((add_lt_add_of_le_of_lt (hf hw) h).trans_eq (by norm_num))
    exact h' (congrArg f e)
  exact wrapFun_eq f ((hf hx).trans_lt (by norm_num))

theorem Short.wrap_ev (hf : Short f) {j : Λ n} (h : ‖x + grid j‖ < 3 / 4) :
    wrapFun f =ᶠ[𝓝 x] fun y => f (y + grid j) := by
  have hc : Continuous (fun y => ‖y + grid j‖) := by fun_prop
  exact ((hc.tendsto x).eventually (gt_mem_nhds h)).mono fun y hy =>
    (tPer_wrapFun f y j).symm.trans (hf.wrap_eq hy)

end

section

variable [NormedAddCommGroup E] {f : V n → E}

theorem Short.periodSum_eq (hf : Short f) : periodSum f = wrapFun f := by
  funext x
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  rw [periodSum, tsum_eq_single j, hj, wrapFun]
  intro l hl
  by_contra h
  refine hl (grid_gap ?_)
  rw [← add_sub_add_left_eq_sub (grid l) (grid j) x, hj]
  exact (norm_sub_le ..).trans_lt ((add_le_add (hf h) (norm_wrap x)).trans_lt (by norm_num))

variable [NormedSpace ℝ E]

private theorem wrap_grid_lt {j : Λ n} (hj : x + grid j = wrap x) :
    ‖x + grid j‖ < 3 / 4 := by
  rw [hj]; exact (norm_wrap x).trans_lt (by norm_num)

theorem Short.contDiff_wrap (hf : Short f) (hd : ContDiff ℝ k f) :
    ContDiff ℝ k (wrapFun f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  exact (hd.contDiffAt.comp _ (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq
    (hf.wrap_ev (wrap_grid_lt hj))

theorem Short.jnorm_wrap (hf : Short f) (l : ℕ) (x : V n) :
    jnorm l (wrapFun f) x = jnorm l f (wrap x) := by
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  rw [jnorm_congr (hf.wrap_ev (wrap_grid_lt hj)), jnorm_comp_add_right, hj]

theorem Short.pd_wrap (hf : Short f) (i : Fin n) : pd i (wrapFun f) = wrapFun (pd i f) := by
  funext x
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  rw [(hf.wrap_ev (wrap_grid_lt hj)).pd_eq, pd, fderiv_comp_add_right, hj]
  rfl

end

/-! ## Patch algebra -/

variable {η θ : V n → ℝ}

theorem mem_patchAt (h : Annular η) {j : ℤ} :
    j ∈ patchAt η x ↔ η (dy (-j) x) ≠ 0 := by
  simp only [patchAt, dite_eq_left (h.finite x), Set.Finite.mem_toFinset]
  rfl

section

variable [AddCommMonoid E] [Module ℝ E]

theorem look_apply (j : ℤ) (η : V n → ℝ) (f : V n → E) (x : V n) :
    look j η f x = η (wrap x) • f (dy j (wrap x)) := by
  rw [look_def]; rfl

theorem look_eq (j : ℤ) (η : V n → ℝ) (f : V n → E) (hx : ‖x‖ < 1 / 2) :
    look j η f x = η x • f (dy j x) := by
  rw [look_apply, wrap_eq hx]

theorem tPer_look (j : ℤ) (η : V n → ℝ) (f : V n → E) : TPer (look j η f) := by
  rw [look_def]
  exact tPer_wrapFun _

theorem look_recenter (i j : ℤ) (η : V n → ℝ) (f : V n → E) :
    look i η (recenter j f) = look (i + j) η f :=
  funext fun _ => by rw [look_apply, look_apply, recenter_apply, add_comm, dy_add]

theorem look_congr (j : ℤ) {f g : V n → E}
    (h : ∀ y, η y ≠ 0 → f (dy j y) = g (dy j y)) :
    look j η f = look j η g := by
  funext x
  rw [look_apply, look_apply]
  by_cases hx : η (wrap x) = 0
  · rw [hx, zero_smul, zero_smul]
  rw [h _ hx]

theorem patch_eq (j : ℤ) (η : V n → ℝ) (v : V n → E) :
    patch j η v = recenter (-j) (η • v) :=
  funext fun _ => patch_apply ..

theorem recenter_patch (i j : ℤ) (η : V n → ℝ) (v : V n → E) :
    recenter i (patch j η v) = patch (j - i) η v := by
  rw [patch_eq, patch_eq, ← recenter_add, neg_sub, sub_eq_add_neg]

theorem patch_look (h : Short η) (j : ℤ) (θ : V n → ℝ) (f : V n → E) (x : V n) :
    patch j η (look j θ f) x = (η (dy (-j) x) * θ (dy (-j) x)) • f x := by
  rw [patch_apply, mul_smul]
  by_cases hx : η (dy (-j) x) = 0
  · rw [hx, zero_smul, zero_smul]
  rw [look_eq _ _ _ ((h hx).trans_lt (by norm_num)), dy_dy_neg]

theorem patch_ne (j : ℤ) {v : V n → E} (h : patch j η v x ≠ 0) : η (dy (-j) x) ≠ 0 :=
  fun he => h (by rw [patch_apply, he, zero_smul])

protected theorem Annular.patch (h : Annular η) (j : ℤ) (v : V n → E) :
    Annular (patch j η v) := by
  rw [patch_eq]
  exact (h.smul_left v).recenter _

theorem patchSum_finsum (h : Annular η) (v : ℤ → V n → E) (x : V n) :
    patchSum η v x = ∑ᶠ j, patch j η (v j) x := by
  rw [patchSum_apply]
  exact (finsum_eq_sum_of_support_subset _ fun j hj =>
    (mem_patchAt h).mpr (patch_ne j hj)).symm

theorem patchSum_eq (h : Annular η) (v : ℤ → V n → E) {t : Finset ℤ}
    (ht : ∀ j : ℤ, η (dy (-j) x) ≠ 0 → j ∈ t) :
    patchSum η v x = ∑ j ∈ t, patch j η (v j) x := by
  rw [patchSum_finsum h]
  exact finsum_eq_sum_of_support_subset _ fun j hj => ht j (patch_ne j hj)

theorem patchSum_at_zero (h : Annular η) (v : ℤ → V n → E) : patchSum η v 0 = 0 := by
  simp only [patchSum_apply, patch_apply, dy_of_zero, h.at_zero, zero_smul, Finset.sum_const_zero]

theorem recenter_patchSum (h : Annular η) (i : ℤ) (v : ℤ → V n → E) :
    recenter i (patchSum η v) = patchSum η (fun j => v (j + i)) := by
  funext x
  rw [recenter_apply, patchSum_finsum h, patchSum_finsum h,
    ← finsum_comp_equiv (Equiv.addRight i)]
  refine finsum_congr fun j => ?_
  change recenter i (patch (j + i) η (v (j + i))) x = _
  rw [recenter_patch, add_sub_cancel_right]

theorem patchSum_local (h : Annular η) (hx : x ≠ 0) :
    ∃ t : Finset ℤ, ∀ᶠ y in 𝓝 x, ∀ v : ℤ → V n → E,
      patchSum η v y = (∑ j ∈ t, patch j η (v j)) y := by
  obtain ⟨K, hn, hc, h₀⟩ := tile_nhds hx
  obtain ⟨t, ht⟩ := h.overlaps hc h₀
  exact ⟨t, (eventually_mem_set.mpr hn).mono fun y hy _ => by
    rw [Finset.sum_apply]
    exact patchSum_eq h _ fun j => ht j y hy⟩

theorem lookPatch_overlap (hη : Annular η) (hθ : Annular θ) :
    ∃ t : Finset ℤ, ∀ i (v : ℤ → V n → E),
      look i η (patchSum θ v) =
        ∑ j ∈ t, look 0 η (patch j θ (v (j + i))) := by
  obtain ⟨t, ht⟩ := hθ.overlaps hη.compact hη.off_zero
  refine ⟨t, fun i v => ?_⟩
  rw [← map_sum, ← show look 0 η (recenter i (patchSum θ v)) =
    look i η (patchSum θ v) by rw [look_recenter, zero_add], recenter_patchSum hθ]
  refine look_congr 0 fun y hy => ?_
  rw [dy_zero, Finset.sum_apply]
  exact patchSum_eq hθ _ fun j => ht j y (subset_tsupport η hy)

end

/-! ## Smoothness and limits -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isCd_patch (hη : IsCd k η) (j : ℤ) {v : V n → E} (hv : ContDiff ℝ k v) :
    IsCd k (patch j η v) := by
  rw [patch_eq]
  have h : IsCd k (η • v) :=
    ⟨show η 0 • v 0 = 0 by rw [hη.at_zero, zero_smul],
      fun hx => (hη.contDiffAt hx).smul hv.contDiffAt⟩
  exact h.recenter _

theorem isCd_patchSum_of (ha : Annular η) {v : ℤ → V n → E}
    (h : ∀ j, IsCd k (patch j η (v j))) :
    IsCd k (patchSum η v) := by
  refine ⟨patchSum_at_zero ha v, fun {x} hx => ?_⟩
  obtain ⟨t, ht⟩ := patchSum_local (E := E) ha hx
  have hs : IsCd k (∑ j ∈ t, patch j η (v j)) := .sum fun j _ => h j
  exact (hs.contDiffAt hx).congr_of_eventuallyEq (ht.mono fun _ hy => hy v)

theorem isCd_patchSum (ha : Annular η) (hη : IsCd k η)
    {v : ℤ → V n → E} (hv : ∀ j, ContDiff ℝ k (v j)) : IsCd k (patchSum η v) :=
  isCd_patchSum_of ha fun j => isCd_patch hη j (hv j)

theorem Short.smul_left (hη : Short η) (f : V n → E) : Short (η • f) :=
  hη.of_vanish fun x hx => show η x • f x = 0 by rw [hx, zero_smul]

theorem contDiff_look (h : Mask η) (hk : k ≤ ∞) (j : ℤ) {f : V n → E}
    (hf : IsCd k f) : ContDiff ℝ k (look j η f) := by
  rw [look_def]
  exact (h.short.smul_left (recenter j f)).contDiff_wrap
    ((h.annular.smul_left _).contDiff ((h.isCd.of_le hk).smul (hf.recenter j)))

theorem continuous_look_map (j : ℤ) (η : V n → ℝ) :
    Continuous (look (E := E) j η) := by
  refine continuous_pi fun x => ?_
  simp only [look_apply]
  exact continuous_const.smul (continuous_apply _)

theorem continuous_patch_map (j : ℤ) (η : V n → ℝ) :
    Continuous (patch (E := E) j η) := by
  refine continuous_pi fun x => ?_
  simp only [patch_apply]
  exact continuous_const.smul (continuous_apply _)

theorem continuous_patchSum_map (η : V n → ℝ) :
    Continuous (patchSum (E := E) η) := by
  refine continuous_pi fun x => ?_
  simp only [patchSum_apply]
  exact continuous_finsetSum _ fun j _ => (continuous_apply x).comp
    ((continuous_patch_map j η).comp (continuous_apply j))

end

/-! ## The spot frame -/

/-- Spot masks are supported on three dyadic steps. -/
def spotBand : Set (V n) := band (shift (-6)) (shift (-3))

theorem mem_spotBand : x ∈ spotBand ↔ rad x ∈ Icc (1 / 64) (1 / 8) := by
  rw [spotBand, mem_band_iff, exp_shift, exp_shift]
  norm_num

theorem isCompact_spotBand : IsCompact (spotBand (n := n)) := isCompact_band ..

theorem spotBand_region : spotBand ⊆ {x : V n | x ≠ 0 ∧ ‖x‖ < 1 / 4} :=
  fun _ hx => ⟨hx.1, (norm_le_rad _).trans_lt ((mem_spotBand.mp hx).2.trans_lt (by norm_num))⟩

section

theorem spotSeed_one (hx : rad x ∈ Icc (1 / 32) (1 / 16)) : spotSeed x = 1 := by
  obtain ⟨h₁, h₂⟩ := hx
  rw [spotSeed, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 64 * rad x - 1),
    one_mul, Real.smoothTransition.eq_one_iff_one_le]
  linarith

theorem support_spotSeed : Function.support (spotSeed (n := n)) ⊆ spotBand := by
  intro x hx
  simp only [Function.mem_support, spotSeed, mul_ne_zero_iff,
    Ne, Real.smoothTransition.zero_iff_nonpos, not_le] at hx
  rw [mem_spotBand]
  constructor <;> linarith [hx.1, hx.2]

theorem mask_spotSeed : Mask (spotSeed (n := n)) := by
  have ha : Annular (spotSeed (n := n)) :=
    ⟨_, isCompact_spotBand, fun h => h.1 rfl, support_spotSeed⟩
  refine ⟨ha.smooth_off fun x hx => ?_, _, isCompact_spotBand, spotBand_region, support_spotSeed⟩
  have hr := contDiffAt_rad (k := ∞) hx
  exact (Real.smoothTransition.contDiffAt.comp _
    ((contDiffAt_const.mul hr).sub contDiffAt_const)).mul
    (Real.smoothTransition.contDiffAt.comp _
      (contDiffAt_const.sub (contDiffAt_const.mul hr)))

theorem exists_spotSeed_one (hx : x ≠ 0) : ∃ j : ℤ, spotSeed (dy (-j) x) = 1 := by
  obtain ⟨m, hm⟩ := exists_dy_mem_band hx (shift (-5)) zero_lt_one
  rw [mul_one, ← shift_add, mem_band_iff, exp_shift, exp_shift] at hm
  refine ⟨-m, spotSeed_one ?_⟩
  norm_num at hm ⊢
  exact hm

private def seedSq (x : V n) : ℝ := spotSeed x ^ 2

private theorem mask_seedSq : Mask (seedSq (n := n)) := by
  have he : seedSq (n := n) = spotSeed * spotSeed := funext fun _ => sq _
  rw [he]
  exact mask_spotSeed.mul_off fun _ _ => mask_spotSeed.smooth.contDiffAt

private def energy : V n → ℝ := patchSum seedSq (fun _ _ => (1 : ℝ))

private theorem energy_dy (j : ℤ) (x : V n) : energy (dy j x) = energy x :=
  congrFun (recenter_patchSum mask_seedSq.annular j _) x

private theorem isCd_energy : IsCd ∞ (energy (n := n)) :=
  isCd_patchSum mask_seedSq.annular mask_seedSq.isCd fun _ => contDiff_const

private theorem energy_pos (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨j, hj⟩ := exists_spotSeed_one hx
  have hm : j ∈ patchAt seedSq x :=
    (mem_patchAt mask_seedSq.annular).mpr (by rw [seedSq, hj, one_pow]; exact one_ne_zero)
  rw [energy, patchSum_apply]
  simp only [patch_apply, smul_eq_mul, mul_one]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, hm,
    by rw [seedSq, hj, one_pow]; exact one_pos⟩

private theorem mask_formula (x : V n) : spotMask x = spotSeed x / √(energy x) :=
  spotMask_def x

private theorem support_reduction : Function.support (spotMask (n := n)) ⊆
    Function.support spotSeed :=
  fun _ hx he => hx (by rw [mask_formula, he, zero_div])

theorem support_spotMask : Function.support (spotMask (n := n)) ⊆ spotBand :=
  support_reduction.trans support_spotSeed

theorem mask_spotMask : Mask (spotMask (n := n)) := by
  refine mask_spotSeed.of_subset (support_reduction.trans (subset_tsupport _)) fun x hx => ?_
  rw [funext mask_formula]
  exact mask_spotSeed.smooth.contDiffAt.div
    ((isCd_energy.contDiffAt hx).sqrt (energy_pos hx).ne')
    (Real.sqrt_pos.mpr (energy_pos hx)).ne'

theorem spotMask_nonneg (x : V n) : 0 ≤ spotMask x := by
  rw [mask_formula]
  exact div_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)) (Real.sqrt_nonneg _)

theorem spot_partition (hx : x ≠ 0) :
    ∑ᶠ j : ℤ, spotMask (dy (-j) x) ^ 2 = 1 := by
  have he : energy x = ∑ᶠ j : ℤ, spotSeed (dy (-j) x) ^ 2 := by
    rw [energy, patchSum_finsum mask_seedSq.annular]
    simp only [patch_apply, smul_eq_mul, mul_one, seedSq]
  simp only [mask_formula, energy_dy, div_pow, Real.sq_sqrt (energy_pos hx).le]
  simp only [div_eq_mul_inv]
  rw [← finsum_mul, ← he, mul_inv_cancel₀ (energy_pos hx).ne']

theorem spot_sum (hx : x ≠ 0) {t : Finset ℤ}
    (ht : ∀ j : ℤ, spotMask (dy (-j) x) ≠ 0 → j ∈ t) :
    ∑ j ∈ t, spotMask (dy (-j) x) ^ 2 = 1 := by
  rw [← spot_partition hx]
  exact (finsum_eq_sum_of_support_subset _ fun j hj =>
    ht j (fun he => hj (by rw [he]; norm_num))).symm

end

section

theorem cylDens_pos (hx : x ≠ 0) : 0 < cylDens x :=
  inv_pos.mpr (pow_pos (rad_pos_iff.mpr hx) _)

theorem contDiffAt_cylDens (hx : x ≠ 0) : ContDiffAt ℝ k cylDens x :=
  ((contDiffAt_rad hx).pow _).inv (pow_ne_zero _ (rad_eq_zero.not.mpr hx))

theorem mask_spotIn : Mask (spotIn (n := n)) :=
  mask_spotMask.mul_off fun _ hx => (contDiffAt_cylDens hx).sqrt (cylDens_pos hx).ne'

theorem mask_spotOut : Mask (spotOut (n := n)) :=
  mask_spotMask.mul_off fun _ hx =>
    ((contDiffAt_cylDens hx).sqrt (cylDens_pos hx).ne').inv
      (Real.sqrt_pos.mpr (cylDens_pos hx)).ne'

theorem spotIn_ne : spotIn x ≠ 0 ↔ spotMask x ≠ 0 := by
  rw [spotIn, mul_ne_zero_iff, and_iff_left_iff_imp]
  exact fun h => (Real.sqrt_pos.mpr (cylDens_pos (support_spotMask h).1)).ne'

theorem spotOut_ne : spotOut x ≠ 0 ↔ spotMask x ≠ 0 := by
  rw [spotOut, mul_ne_zero_iff, and_iff_left_iff_imp]
  exact fun h => inv_ne_zero (Real.sqrt_pos.mpr (cylDens_pos (support_spotMask h).1)).ne'

theorem support_spotIn : Function.support (spotIn (n := n)) ⊆ spotBand :=
  fun _ h => support_spotMask (spotIn_ne.mp h)

theorem support_spotOut : Function.support (spotOut (n := n)) ⊆ spotBand :=
  fun _ h => support_spotMask (spotOut_ne.mp h)

theorem spotOut_mul_spotIn (x : V n) : spotOut x * spotIn x = spotMask x ^ 2 := by
  rw [spotOut, spotIn, mul_mul_mul_comm, ← sq]
  by_cases hx : x = 0
  · simp only [hx, mask_spotMask.at_zero, sq, zero_mul]
  rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (cylDens_pos hx)).ne', mul_one]

theorem cylDens_mul_spotOut (x : V n) : cylDens x * spotOut x = spotIn x := by
  by_cases hx : x = 0
  · rw [hx, mask_spotOut.at_zero, mask_spotIn.at_zero, mul_zero]
  have hp := cylDens_pos hx
  rw [spotOut, spotIn, mul_left_comm, ← div_eq_mul_inv, Real.div_sqrt]

end

section

variable [AddCommMonoid E] [Module ℝ E]

theorem putSpot_spot (j : ℤ) (f : V n → E) (x : V n) :
    putSpot j (spot j f) x = spotMask (dy (-j) x) ^ 2 • f x := by
  rw [putSpot, spot, patch_look mask_spotOut.short, spotOut_mul_spotIn]

theorem putSpots_finsum (v : ℤ → V n → E) (x : V n) :
    putSpots v x = ∑ᶠ j : ℤ, putSpot j (v j) x :=
  patchSum_finsum mask_spotOut.annular v x

theorem putSpots_at_zero (v : ℤ → V n → E) : putSpots v 0 = 0 :=
  patchSum_at_zero mask_spotOut.annular v

/-- Exact reconstruction from the spots. -/
theorem putSpots_spot {f : V n → E} (h : f 0 = 0) :
    putSpots (fun j => spot j f) = f := by
  funext x
  by_cases hx : x = 0
  · rw [hx, putSpots_at_zero, h]
  rw [putSpots, patchSum_apply]
  change ∑ j ∈ patchAt spotOut x, putSpot j (spot j f) x = _
  simp only [putSpot_spot, ← Finset.sum_smul]
  rw [spot_sum hx, one_smul]
  exact fun _ hj => (mem_patchAt mask_spotOut.annular).mpr (spotOut_ne.mpr hj)

theorem spot_ext {f g : V n → E} (hf : f 0 = 0) (hg : g 0 = 0)
    (h : ∀ j, spot j f = spot j g) : f = g := by
  rw [← putSpots_spot hf, ← putSpots_spot hg]
  exact congrArg putSpots (funext h)

theorem tPer_spot (j : ℤ) (f : V n → E) : TPer (spot j f) :=
  tPer_look j _ f

theorem spot_recenter (i j : ℤ) (f : V n → E) :
    spot i (recenter j f) = spot (i + j) f :=
  look_recenter ..

theorem recenter_putSpots (i : ℤ) (v : ℤ → V n → E) :
    recenter i (putSpots v) = putSpots (fun j => v (j + i)) :=
  recenter_patchSum mask_spotOut.annular i v

end

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsCd.contDiff_spot {f : V n → E} (hf : IsCd k f) (hk : k ≤ ∞) (j : ℤ) :
    ContDiff ℝ k (spot j f) :=
  contDiff_look mask_spotIn hk j hf

theorem isCd_putSpots (hk : k ≤ ∞) {v : ℤ → V n → E}
    (hv : ∀ j, ContDiff ℝ k (v j)) : IsCd k (putSpots v) :=
  isCd_patchSum mask_spotOut.annular (mask_spotOut.isCd.of_le hk) hv

theorem isCd_iff_spot {f : V n → E} (hk : k ≤ ∞) :
    IsCd k f ↔ f 0 = 0 ∧ ∀ j, ContDiff ℝ k (spot j f) := by
  refine ⟨fun hf => ⟨hf.at_zero, hf.contDiff_spot hk⟩, fun h => ?_⟩
  rw [← putSpots_spot h.1]
  exact isCd_putSpots hk h.2

theorem continuous_spot_map (j : ℤ) : Continuous (spot (n := n) (E := E) j) :=
  continuous_look_map ..

theorem continuous_putSpots_map : Continuous (putSpots (n := n) (E := E)) :=
  continuous_patchSum_map _

end

/-! ## Quantitative jet estimates -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform comparison of the two pointwise jet norms on a compact region. -/
theorem cd_compare {K : Set (V n)} (hK : IsCompact K) (h₀ : 0 ∉ K) (l : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ f : V n → E, IsCd l f → ∀ y ∈ K,
      cnorm l f y ≤ C * jnorm l f y ∧ jnorm l f y ≤ C * cnorm l f y := by
  let A : V n → ℝ := fun y => (max 1 (rad y))^l
  let B : V n → ℝ := fun y => (max 1 (rad y)⁻¹)^l
  have hn (y) (hy : y ∈ K) : rad y ≠ 0 := rad_eq_zero.not.mpr (ne_of_mem_of_not_mem hy h₀)
  have hA : ContinuousOn A K := (continuousOn_const.sup continuous_rad.continuousOn).pow _
  have hB : ContinuousOn B K :=
    (continuousOn_const.sup (continuous_rad.continuousOn.inv₀ hn)).pow _
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (hA.sup hB)).bddAbove
  refine ⟨_, le_max_left 0 C, fun f hf y hy => ?_⟩
  have hn' := ne_of_mem_of_not_mem hy h₀
  have hb : max (A y) (B y) ≤ max 0 C := (hC (mem_image_of_mem _ hy)).trans (le_max_right ..)
  exact ⟨(cnorm_le_jnorm (hf.contDiffAt hn')).trans (mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans hb) (jnorm_nonneg ..)),
    (jnorm_le_cnorm hf hn').trans (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans hb) (cnorm_nonneg ..))⟩

private theorem mask_ev {η : V n → ℝ} (hx : x ∉ tsupport η) (f : V n → E) :
    η • f =ᶠ[𝓝 x] 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun y hy =>
    show η y • f y = 0 by rw [hy, Pi.zero_apply, zero_smul]

theorem look_cd_bound (hη : Mask η) (l : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℤ) (f : V n → E) r, CdBall l f r →
      ∀ x, jnorm l (look j η f) x ≤ C * r := by
  obtain ⟨a, ha⟩ := hη.annular.cd_mem (l := l) (hη.isCd.of_le (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨b, hb, hcomp⟩ := cd_compare (E := E) hη.annular.compact hη.annular.off_zero l
  have h₀ := mul_nonneg hb (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) l) ha.nonneg)
  refine ⟨_, h₀, fun j f r hf x => ?_⟩
  have h := ha.smul (hf.recenter j)
  rw [look_def]
  change jnorm l (wrapFun (η • recenter j f)) x ≤ _
  rw [(hη.short.smul_left _).jnorm_wrap]
  by_cases hx : wrap x ∈ tsupport η
  · rw [mul_assoc b]
    exact (hcomp _ h.isCd _ hx).2.trans
      (mul_le_mul_of_nonneg_left (h.bound (hη.region hx).1) hb)
  · rw [jnorm_congr (mask_ev hx _), jnorm_zero_fun]
    exact mul_nonneg h₀ hf.nonneg

theorem patch_cd_bound {l : ℕ} (ha : Annular η) (hd : IsCd l η) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℤ) (v : V n → E) r, ContDiff ℝ l v →
      (∀ x, jnorm l v x ≤ r) → CdBall l (patch j η v) (C * r) := by
  have hη := ha.contDiff hd
  obtain ⟨a, hb⟩ := (ha.compact.image_of_continuousOn
    (hη.continuous_jnorm.continuousOn)).bddAbove
  obtain ⟨b, hb', hcomp⟩ := cd_compare (E := E) ha.compact ha.off_zero l
  have h₀ := mul_nonneg hb' (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) l)
    (le_max_left 0 a))
  refine ⟨_, h₀, fun j v r hv hr => ?_⟩
  rw [patch_eq]
  have hr' := mul_nonneg h₀ ((jnorm_nonneg ..).trans (hr 0))
  have h := (ha.smul_left v).isCd (hη.smul hv)
  refine CdBall.recenter ⟨h, hr', fun {x} _ => ?_⟩ _
  by_cases hx : x ∈ tsupport η
  · rw [mul_assoc b]
    refine (hcomp _ h x hx).1.trans (mul_le_mul_of_nonneg_left ?_ hb')
    refine (jnorm_smul hη.contDiffAt hv.contDiffAt).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hr x) (jnorm_nonneg ..)
        (mul_nonneg (by positivity) (le_max_left ..)))
    exact (hb (mem_image_of_mem _ hx)).trans (le_max_right ..)
  · rw [cnorm_congr (mask_ev hx _), cnorm_zero_fun]
    exact hr'

theorem patchSum_cd_bound {l : ℕ} (ha : Annular η) (hd : IsCd l η) :
    ∃ C, 0 ≤ C ∧ ∀ (v : ℤ → V n → E) r, (∀ j, ContDiff ℝ l (v j)) →
      (∀ j x, jnorm l (v j) x ≤ r) → CdBall l (patchSum η v) (C * r) := by
  obtain ⟨K, hc, hn, hs⟩ := exists_compact_between
    (isCompact_band (n := n) 0 (0 + shift 1)) isClosed_singleton.isOpen_compl
    (fun _ hx => show _ ≠ (0 : V n) from hx.1)
  obtain ⟨t, ht⟩ := ha.overlaps hc (fun h => hs h rfl)
  obtain ⟨b, hb, h⟩ := patch_cd_bound (E := E) ha hd
  have h₀ := Finset.sum_nonneg (s := t) fun _ _ => hb
  refine ⟨_, h₀, fun v r hv hr => cdBall_of_band (a := 0) one_pos (patchSum_at_zero ha v)
    (mul_nonneg h₀ ((jnorm_nonneg ..).trans (hr 0 0))) fun j x hx =>
      ⟨((isCd_patchSum ha hd hv).recenter _).contDiffAt hx.1, ?_⟩⟩
  rw [mul_one, recenter_patchSum ha]
  let u k := v (k + j)
  have he : patchSum η u =ᶠ[𝓝 x] ∑ k ∈ t, patch k η (u k) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp (hn hx)] with y hy
    rw [Finset.sum_apply]
    exact patchSum_eq ha _ fun k => ht k y hy
  change cnorm l (patchSum η u) x ≤ _
  rw [cnorm_congr he, Finset.sum_mul]
  exact CdBall.bound ((cdGauge_valid l).sum fun k _ => h k (u k) _ (hv _) (hr _)) hx.1

theorem of_spot_cd_bound (l : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (f : V n → E) r, f 0 = 0 →
      (∀ j, ContDiff ℝ l (spot j f)) →
      (∀ j x, jnorm l (spot j f) x ≤ r) → CdBall l f (C * r) := by
  obtain ⟨C, hC, h⟩ := patchSum_cd_bound (E := E) (n := n) (l := l)
    mask_spotOut.annular (mask_spotOut.isCd.of_le (WithTop.coe_le_coe.mpr le_top))
  refine ⟨C, hC, fun f r hf hv hr => ?_⟩
  rw [← putSpots_spot hf]
  exact h _ r hv hr

end

/-! ## Local convergence of jets -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} {f : ι → V n → E} {g : V n → E}

theorem tendsCOn_wrap (h : TendsCOn k l f g univ) (hf : ∀ᶠ i in l, Short (f i))
    (hg : Short g) : TendsCOn k l (fun i => wrapFun (f i)) (wrapFun g) univ := by
  intro x _
  obtain ⟨j, hj⟩ := exists_wrap_grid x
  have h₁ : ContDiffAt ℝ k (fun y => y + grid j) x := contDiffAt_id.add contDiffAt_const
  have h₂ := wrap_grid_lt hj
  refine (h₁.tendsCAt.andThen (h _ trivial)).congr ?_ (hg.wrap_ev h₂).symm
  have hc : Continuous (fun y => ‖y + grid j‖) := by fun_prop
  filter_upwards [tendsto_fst.eventually hf,
    tendsto_snd.eventually ((hc.tendsto x).eventually (gt_mem_nhds h₂))] with z hz he
  exact (hz.wrap_ev he).symm.self_of_nhds

theorem tendsCOn_look (hη : Mask η) (hk : k ≤ ∞) (j : ℤ)
    (h : TendsCOn k l f g ({0}ᶜ)) :
    TendsCOn k l (fun i => look j η (f i)) (look j η g) univ := by
  simp only [look_def]
  refine tendsCOn_wrap ?_ (.of_forall fun i => hη.short.smul_left (recenter j (f i)))
    (hη.short.smul_left (recenter j g))
  intro x _
  by_cases hx : x = 0
  · subst x
    have he (v : V n → E) (y : V n) (hy : η y = 0) : 0 = η y • v (dy j y) := by rw [hy, zero_smul]
    have hz : TendsCAt k l (fun _ => (0 : V n → E)) 0 0 := contDiffAt_const.tendsCAt
    exact hz.congr ((tendsto_snd.eventually hη.annular.ev_zero).mono fun _ => he _ _)
      (hη.annular.ev_zero.mono fun _ => he _ _)
  exact (hη.smooth.of_le hk).contDiffAt.tendsCAt.smul
    ((contDiff_dy j).contDiffAt.tendsCAt.andThen (h _ ((dy_eq_zero j).not.mpr hx)))

theorem tendsCOn_patchSum {v : ι → ℤ → V n → E} {u : ℤ → V n → E}
    (ha : Annular η) (hη : IsCd k η)
    (h : ∀ j, TendsCOn k l (fun i => v i j) (u j) ({0}ᶜ)) :
    TendsCOn k l (fun i => patchSum η (v i)) (patchSum η u) ({0}ᶜ) := by
  intro x hx
  obtain ⟨t, ht⟩ := patchSum_local (E := E) ha hx
  simp only [Finset.sum_apply] at ht
  have hp (j : ℤ) : TendsCAt k l (fun i => patch j η (v i j)) (patch j η (u j)) x := by
    have hn := (dy_eq_zero (-j)).not.mpr hx
    simp only [patch_eq]
    exact (contDiff_dy (-j)).contDiffAt.tendsCAt.andThen
      ((hη.contDiffAt hn).tendsCAt.smul (h j _ hn))
  exact (TendsCAt.sum (s := t) fun j _ => hp j).congr
    ((tendsto_snd.eventually ht).mono fun _ hy => (hy _).symm) (ht.mono fun _ hy => (hy _).symm)

theorem tendsCOn_iff_spot (hk : k ≤ ∞) (hf : ∀ i, f i 0 = 0) (hg : g 0 = 0) :
    TendsCOn k l f g ({0}ᶜ) ↔
      ∀ j, TendsCOn k l (fun i => spot j (f i)) (spot j g) univ := by
  refine ⟨fun h j => tendsCOn_look mask_spotIn hk j h, fun h => ?_⟩
  have he : TendsCOn k l (fun i => putSpots (fun j => spot j (f i)))
      (putSpots fun j => spot j g) ({0}ᶜ) :=
    tendsCOn_patchSum mask_spotOut.annular (mask_spotOut.isCd.of_le hk)
      fun j _ _ => h j _ trivial
  simpa only [putSpots_spot (hf _), putSpots_spot hg] using he

end

/-! ## Localization identities -/

section

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : V n → E} (i : Fin n)

theorem Mask.mul_rad (hη : Mask η) : Mask (η * rad) :=
  hη.mul_off fun _ => contDiffAt_rad

/-- Derivative through a mask. -/
theorem pd_look (hη : Mask η) (hf : IsCd 1 f) (j : ℤ) :
    pd i (look j η f) =
      look j (pd i η) f + look j (η / rad) (rpd i f) := by
  rw [look_def, show (fun y => η y • f (dy j y)) = η • recenter j f from rfl,
    (hη.short.smul_left _).pd_wrap]
  funext x
  rw [wrapFun, Pi.add_apply, look_apply, look_apply, ← recenter_apply j f,
    ← recenter_apply j (rpd i f), ← rpd_recenter]
  by_cases hx : wrap x = 0
  · have ha := hη.annular.smul_left (recenter j f)
    rw [hx, ha.ev_zero.pd_eq, pd_zero, (hη.pd i).at_zero, zero_smul, rpd_at_zero, smul_zero,
      add_zero]
  rw [pd_smul (hη.smooth.differentiable (by simp) _)
    ((hf.recenter j).differentiableAt hx one_ne_zero), rpd, smul_smul, Pi.div_apply,
    div_mul_cancel₀ _ (rad_eq_zero.not.mpr hx)]

theorem look_rpd (hη : Mask η) (hf : IsCd 1 f) (j : ℤ) :
    look j η (rpd i f) =
      pd i (look j (η * rad) f) - look j (pd i (η * rad)) f := by
  have he : η * rad / rad = η := by
    funext x
    rw [Pi.div_apply, Pi.mul_apply]
    by_cases hx : x = 0
    · rw [hx, hη.at_zero, zero_mul, zero_div]
    exact mul_div_cancel_right₀ _ (rad_eq_zero.not.mpr hx)
  rw [pd_look i hη.mul_rad hf, he, add_sub_cancel_left]

theorem rpd_patch (hd : IsCd 1 η) {v : V n → E} (hv : ContDiff ℝ 1 v) (j : ℤ) :
    rpd i (patch j η v) =
      patch j (rpd i η) v + patch j (η * rad) (pd i v) := by
  rw [patch_eq, patch_eq, patch_eq, rpd_recenter, ← map_add]
  congr 1
  funext x
  change rpd i (η • v) x = rpd i η x • v x + (η x * rad x) • pd i v x
  by_cases hx : x = 0
  · rw [hx, rpd_at_zero, rpd_at_zero, hd.at_zero, zero_mul, zero_smul, zero_smul, zero_add]
  rw [rpd, pd_smul (hd.differentiableAt hx one_ne_zero)
    (hv.differentiable one_ne_zero _), smul_add, rpd, smul_assoc, mul_smul,
    smul_comm (rad x) (η x)]

end

section

variable [AddCommMonoid E] [Module ℝ E]
  [AddCommMonoid F] [Module ℝ F]

theorem look_map (j : ℤ) (η : V n → ℝ) (f : V n → E) (L : E →ₗ[ℝ] F) :
    look j η (L ∘ f) = L ∘ look j η f :=
  funext fun _ => by rw [look_apply, Function.comp_apply, Function.comp_apply, look_apply, map_smul]

theorem patch_map (j : ℤ) (η : V n → ℝ) (f : V n → E) (L : E →ₗ[ℝ] F) :
    patch j η (L ∘ f) = L ∘ patch j η f :=
  funext fun _ => by
    rw [patch_apply, Function.comp_apply, Function.comp_apply, patch_apply, map_smul]

theorem patchSum_map (η : V n → ℝ) (v : ℤ → V n → E) (L : E →ₗ[ℝ] F) :
    patchSum η (fun j => L ∘ v j) = L ∘ patchSum η v :=
  funext fun _ => by simp only [patchSum_apply, patch_map, Function.comp_apply, map_sum]

theorem Annular.finite_look {f : V n → E} (hf : Annular f) (hη : Annular η) :
    (Function.support fun j => look j η f).Finite := by
  obtain ⟨t, ht⟩ := hη.overlaps hf.compact hf.off_zero
  refine t.finite_toSet.subset fun j hj => ?_
  by_contra h
  refine hj (funext fun x => ?_)
  simp only [look_apply, Pi.zero_apply]
  by_cases hx : f (dy j (wrap x)) = 0
  · rw [hx, smul_zero]
  have he : η (wrap x) = 0 :=
    of_not_not fun h' => h (ht j _ (subset_tsupport _ hx) (by rwa [dy_neg_dy]))
  rw [he, zero_smul]

theorem patchSum_of_support_subset (hη : Annular η) {v : ℤ → V n → E} {t : Finset ℤ}
    (ht : Function.support v ⊆ ↑t) : patchSum η v = ∑ j ∈ t, patch j η (v j) := by
  funext x
  rw [patchSum_finsum hη, Finset.sum_apply]
  exact finsum_eq_sum_of_support_subset _ fun j hj =>
    ht (fun he => hj (by simp only [he, map_zero, Pi.zero_apply]))

theorem annular_iff_spot {f : V n → E} :
    Annular f ↔ f 0 = 0 ∧ (Function.support fun j => spot j f).Finite := by
  refine ⟨fun h => ⟨h.at_zero, h.finite_look mask_spotIn.annular⟩, fun h => ?_⟩
  rw [← putSpots_spot h.1, putSpots, patchSum_of_support_subset mask_spotOut.annular
    (t := h.2.toFinset) (by rw [Set.Finite.coe_toFinset])]
  exact Annular.sum fun _ _ => mask_spotOut.annular.patch _ _

end

section

variable [AddCommGroup E] [Module ℝ E]
  {p : ℕ} {z : Circle} {u : Fin 2 → V n → E}

theorem Twists.look_shift (hu : Twists p z u) (η : V n → ℝ) (j : ℤ) (i : Fin 2) :
    look (j + p) η (u i) = Cyl.cscale z (fun i => look j η (u i)) i := by
  rw [← look_recenter, hu i, map_cscale]

theorem twists_patchSum (hη : Annular η) {v : Fin 2 → ℤ → V n → E}
    (h : ∀ i j, v i (j + p) = cscale z (fun i => v i j) i) :
    Twists p z (fun i => patchSum η (v i)) := by
  intro i
  change recenter p (patchSum η (v i)) = _
  rw [recenter_patchSum hη, ← map_cscale]
  exact congrArg (patchSum η) (funext fun j => (h i j).trans (cscale_eval ..).symm)

theorem twists_iff_spot (h₀ : ∀ i, u i 0 = 0) :
    Twists p z u ↔ ∀ i j, spot (j + p) (u i) = cscale z (fun i => spot j (u i)) i := by
  refine ⟨fun h i j => h.look_shift spotIn j i, fun h => ?_⟩
  have he : (fun i => putSpots (fun j => spot j (u i))) = u :=
    funext fun i => putSpots_spot (h₀ i)
  rw [← he]
  exact twists_patchSum mask_spotOut.annular h

theorem echo_patchSum (hη : Annular η) {v : ℤ → V n → E} (h : ∀ j, v (j + p) = v j) :
    Echo p (patchSum η v) := by
  rw [echo_iff_recenter, recenter_patchSum hη, funext h]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl
