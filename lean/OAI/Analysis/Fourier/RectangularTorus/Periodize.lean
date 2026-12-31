module

public import OAI.Analysis.Fourier.RectangularTorus.Definition
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.Calculus.JointSpatial.Calculus
public import OAI.Analysis.Calculus.RightDerivative.Definition
import OAI.Analysis.Fourier.RectangularTorus.Lattice
import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.Calculus.RightDerivative.Calculus

/-! # Periodizing localized functions

Especially convenient is the regime of a sufficiently small support, so that the
translates are disjoint. We give a local formula uniform in the function
(`eventually_periodize`), which also handles gluing in families.
This makes the calculus local: periodization commutes with maps vanishing
at zero and with curl/divergence, and preserves regularity in space
and time.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section

namespace RectangularTorus

open Set Metric Function Filter Topology
open scoped FastNormed FastVector

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

theorem periodize_perShift (L : ℝ) (f : V d → E) (x) (k) :
    periodize L f (x + perShift L k) = periodize L f x := by
  unfold periodize
  refine Eq.trans ?_ ((Equiv.addLeft k).tsum_eq _)
  apply tsum_congr
  intro j
  congr 1
  rw [add_assoc, ← perShift_add]
  rfl

theorem isPer_periodize (L : ℝ) (f : V d → E) : IsPer L (periodize L f) := by
  exact isPer_iff.mpr (periodize_perShift L f)

variable {L r : ℝ}

/-! ## Linearity -/

section

variable {f g : V d → E}

lemma summable_periodize (hL : 0 < L) (hf : HasCompactSupport f) (x : V d) :
    Summable (fun k => f (x + perShift L k)) := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall x).mp hf.isCompact.isBounded
  apply summable_of_hasFiniteSupport
  refine ((perModes d ⌈R / L⌉₊).finite_toSet).subset fun k hk => mem_perModes.mpr ?_
  have hx : x + perShift L k ∈ closedBall x R := hR (subset_tsupport f hk)
  rw [mem_closedBall, add_comm, dist_add_self_left] at hx
  exact ((le_div_iff₀' hL).mpr (by
    simpa only [abs_of_pos hL] using (norm_perShift_ge L k).trans hx)).trans (Nat.le_ceil _)

lemma periodize_zero (L : ℝ) : periodize L (0 : V d → E) = 0 := by
  funext
  exact tsum_zero

lemma periodize_smul {𝕜 : Type*} [DivisionSemiring 𝕜] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
    (L : ℝ) (a : 𝕜) (f : V d → E) :
    periodize L (a • f) = a • periodize L f := by
  funext
  exact tsum_const_smul'' _

lemma periodize_add (hL : 0 < L) (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    periodize L (f + g) = periodize L f + periodize L g := by
  funext x
  exact (summable_periodize hL hf x).tsum_add (summable_periodize hL hg x)

lemma periodize_sub (hL : 0 < L) (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    periodize L (f - g) = periodize L f - periodize L g := by
  funext x
  exact (summable_periodize hL hf x).tsum_sub (summable_periodize hL hg x)

lemma periodize_sum {ι : Type*} {s : Finset ι} {f : ι → V d → E} (hL : 0 < L)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    periodize L (∑ i ∈ s, f i) = ∑ i ∈ s, periodize L (f i) := by
  funext x
  simp only [periodize, Finset.sum_apply]
  exact Summable.tsum_finsetSum (fun i h => summable_periodize hL (hf i h) x)

end

/-! ## Agreement with the original function -/

/-- Equality in an open box about zero (wider than the fundamental one
if `r < L/2`). All nonzero shifts are then outside the support. -/
theorem periodize_of_coord (hL : 0 < L) {f : V d → E}
    (hf : support f ⊆ closedBall 0 r) {x : V d} (hx : ∀ i, |x i| < L - r) :
    periodize L f x = f x := by
  unfold periodize
  rw [tsum_eq_single 0]
  · rw [perShift_zero, add_zero]
  intro k hk
  by_contra he
  apply hk
  funext i
  have hf' : x + perShift L k ∈ closedBall 0 r := hf he
  rw [mem_closedBall, dist_zero_right] at hf'
  have h := (PiLp.norm_apply_le _ i).trans hf'
  change |x i + L * (k i : ℝ)| ≤ r at h
  change k i = 0
  by_contra ne
  have b := le_abs_shift_add_abs (x i) L ne
  rw [abs_of_pos hL] at b
  exact b.not_gt ((add_lt_add_of_le_of_lt h (hx i)).trans_eq (add_sub_cancel _ _))

theorem periodize_of_norm (hL : 0 < L) {f : V d → E}
    (hf : support f ⊆ closedBall 0 r) {x : V d} (hx : ‖x‖ < L - r) :
    periodize L f x = f x :=
  periodize_of_coord hL hf (fun i => (PiLp.norm_apply_le x i).trans_lt hx)

/-- Periodization is locally the identity near the fundamental box,
for sufficiently small supports; **uniform** in the function. -/
theorem eventually_periodize_of_coord (hL : 0 < L) {x : V d} (hx : ∀ i, |x i| < L - r) :
    ∀ᶠ y in 𝓝 x, ∀ f : V d → E, support f ⊆ closedBall 0 r → periodize L f y = f y := by
  have h : ∀ᶠ y : V d in 𝓝 x, ∀ i, |y i| < L - r := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun y : V d => |y i|) := (PiLp.continuous_apply _ _ i).abs
    exact hc.continuousAt.eventually (gt_mem_nhds (hx i))
  exact h.mono fun _ hy _ hf => periodize_of_coord hL hf hy

private theorem eventually_periodize_of_le (hL : 0 < L) (hr : r < L / 2)
    {x : V d} (hx : ∀ i, |x i| ≤ L / 2) :
    ∀ᶠ y in 𝓝 x, ∀ f : V d → E, support f ⊆ closedBall 0 r → periodize L f y = f y :=
  eventually_periodize_of_coord hL fun i => (hx i).trans_lt (by linarith only [hr])

theorem periodize_eventuallyEq_of_le (hL : 0 < L) (hr : r < L / 2) {f : V d → E}
    (hf : support f ⊆ closedBall 0 r) {x : V d} (hx : ∀ i, |x i| ≤ L / 2) :
    periodize L f =ᶠ[𝓝 x] f :=
  (eventually_periodize_of_le hL hr hx).mono fun _ h => h f hf

theorem eventually_periodize (hL : 0 < L) (hr : r < L / 2)
    {x : V d} (hx : x ∈ perBox L) :
    ∀ᶠ y in 𝓝 x, ∀ f : V d → E, support f ⊆ closedBall 0 r → periodize L f y = f y :=
  eventually_periodize_of_le hL hr (abs_coord_le_of_mem_perBox hx)

theorem periodize_eventuallyEq (hL : 0 < L) (hr : r < L / 2) {f : V d → E}
    (hf : support f ⊆ closedBall 0 r) {x : V d} (hx : x ∈ perBox L) :
    periodize L f =ᶠ[𝓝 x] f :=
  (eventually_periodize hL hr hx).mono (fun _ h => h f hf)

theorem periodize_of_mem (hL : 0 < L) (hr : r < L / 2) {f : V d → E}
    (hf : support f ⊆ closedBall 0 r) {x : V d} (hx : x ∈ perBox L) :
    periodize L f x = f x :=
  (periodize_eventuallyEq hL hr hf hx).eq_of_nhds

/-- Locally, periodization is a translation; the same translation works for
all functions of sufficiently small support. -/
theorem eventually_periodize_shift (hL : 0 < L) (hr : r < L / 2)
    {x : V d} {k} (hx : x + perShift L k ∈ perBox L) :
    ∀ᶠ y in 𝓝 x, ∀ f : V d → E, support f ⊆ closedBall 0 r →
      periodize L f y = f (y + perShift L k) := by
  have h := (continuousAt_id.add_const _).eventually (eventually_periodize (E := E) hL hr hx)
  filter_upwards [h] with y hy f hf
  rw [← periodize_perShift L f y k]
  exact hy f hf

lemma periodize_eventuallyEq_shift (hL : 0 < L) (hr : r < L / 2)
    {x : V d} {k} (hx : x + perShift L k ∈ perBox L)
    {f : V d → E} (hf : support f ⊆ closedBall 0 r) :
    periodize L f =ᶠ[𝓝 x] fun y => f (y + perShift L k) :=
  (eventually_periodize_shift hL hr hx).mono fun _ h => h f hf

theorem norm_periodize_le (hL : 0 < L) (hr : r < L / 2) {f : V d → E}
    (hf : support f ⊆ closedBall 0 r) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) (x) :
    ‖periodize L f x‖ ≤ C := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  rw [(periodize_eventuallyEq_shift hL hr hk hf).eq_of_nhds]
  exact h _

/-! ## Calculus by local translation -/

theorem map_periodize {F : Type*} [NormedAddCommGroup F] (hL : 0 < L) (hr : r < L / 2)
    {f : V d → E} (hf : support f ⊆ closedBall 0 r)
    (g : E → F) (hg : g 0 = 0) :
    g ∘ periodize L f = periodize L (g ∘ f) := by
  funext x
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  have hm : support (g ∘ f) ⊆ closedBall 0 r := fun _ hn =>
    hf (fun h => hn ((congrArg g h).trans hg))
  exact (congrArg g (periodize_eventuallyEq_shift hL hr hk hf).eq_of_nhds).trans
    (periodize_eventuallyEq_shift hL hr hk hm).eq_of_nhds.symm

variable [NormedSpace ℝ E]

lemma contDiff_periodize (hL : 0 < L) (hr : r < L / 2)
    {f : V d → E} (hf : support f ⊆ closedBall 0 r) {n}
    (hd : ContDiff ℝ n f) : ContDiff ℝ n (periodize L f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  exact (hd.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
    (periodize_eventuallyEq_shift hL hr hk hf)

theorem JetBoundOn.periodize (hL : 0 < L) (hr : r < L / 2)
    {f : V d → E} (hf : support f ⊆ closedBall 0 r) {n σ ρ A}
    (hj : JetBoundOn n σ ρ f univ A) : JetBoundOn n σ ρ (RectangularTorus.periodize L f) univ A := by
  intro x _
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  apply ((hj _ trivial).shift (a := perShift L k)).congr
  simpa only [add_comm _ (perShift L k)] using periodize_eventuallyEq_shift hL hr hk hf

section

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable (hL : 0 < L) (hr : r < L / 2)
variable {f : T → V d → E} (hf : ∀ t, support (f t) ⊆ closedBall 0 r)
include hL hr hf

omit [NormedSpace ℝ E] [NormedSpace ℝ T] in
private theorem joint_local (z : T × V d) :
    ∃ a, uncurry (fun t => periodize L (f t)) =ᶠ[𝓝 z] fun y => uncurry f (a + y) := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL z.2
  refine ⟨(0, perShift L k), ?_⟩
  filter_upwards [continuousAt_snd.eventually (eventually_periodize_shift (E := E) hL hr hk)]
    with y hy
  change periodize L (f y.1) y.2 = f (0 + y.1) (perShift L k + y.2)
  rw [zero_add, add_comm, hy _ (hf _)]

lemma periodize_contDiff_joint {n} (hd : ContDiff ℝ n (uncurry f)) :
    ContDiff ℝ n (uncurry fun t => periodize L (f t)) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  obtain ⟨a, h⟩ := joint_local hL hr hf z
  exact (hd.comp (contDiff_const.add contDiff_id)).contDiffAt.congr_of_eventuallyEq h

lemma periodize_jetNorm_joint {n σ ρ A}
    (hj : ∀ z, JetBoundAt n σ ρ (uncurry f) z A) :
    ∀ z, JetBoundAt n σ ρ (uncurry fun t => periodize L (f t)) z A := by
  intro z
  obtain ⟨a, h⟩ := joint_local hL hr hf z
  exact (hj _).shift.congr h

end

theorem SpatialContDiffOn.periodize {T : Type*} [TopologicalSpace T]
    {I : Set T} {f : T → V d → E} {n} (hd : SpatialContDiffOn n f (I ×ˢ univ))
    (hL : 0 < L) (hr : r < L / 2)
    (hf : ∀ t ∈ I, support (f t) ⊆ closedBall 0 r) :
    SpatialContDiffOn n (fun t => RectangularTorus.periodize L (f t)) (I ×ˢ univ) := by
  apply cxOn_of_nhds
  rintro ⟨t, x⟩ -
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  obtain ⟨s, hs, op, hx⟩ := _root_.mem_nhds_iff.mp (eventually_periodize_shift (E := E) hL hr hk)
  refine ⟨I ×ˢ s, ?_, ?_⟩
  · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact prod_mem_prod self_mem_nhdsWithin (op.mem_nhds hx)
  · apply (hd.comp (cxOn_id.add (cxOn_const (perShift L k)))
      (fun _ h => ⟨h.1, trivial⟩)).congr
    intro t y h
    exact (op.eventually_mem h.2).mono fun _ hz => hs hz _ (hf t h.1)

theorem HasDtR.periodize {I : Set ℝ} {f g : ℝ → V d → E} (hd : HasDtR f g I)
    (hL : 0 < L) (hr : r < L / 2)
    (hf : ∀ t ∈ I, support (f t) ⊆ closedBall 0 r)
    (hg : ∀ t ∈ I, support (g t) ⊆ closedBall 0 r) :
    HasDtR (fun t => RectangularTorus.periodize L (f t))
      (fun t => RectangularTorus.periodize L (g t)) I := by
  intro x
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  exact (hd (x + perShift L k)).congr
    (fun t ht => (periodize_eventuallyEq_shift hL hr hk (hf t ht)).eq_of_nhds)
    (fun t ht => (periodize_eventuallyEq_shift hL hr hk (hg t ht)).eq_of_nhds)

variable {𝕜 : Type} [RCLike 𝕜]

private theorem op_periodize [NormedSpace 𝕜 E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {D : (V d → E) → V d → F} {A : Fin d → E →L[𝕜] F} {C : ℝ}
    (h : IsDiffOp D A C) (hL : 0 < L) (hr : r < L / 2)
    {f : V d → E} (hf : support f ⊆ closedBall 0 r) :
    D (periodize L f) = periodize L (D f) := by
  funext x
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  rw [h.congr (periodize_eventuallyEq_shift hL hr hk hf), h.comp_add_right]
  exact (periodize_eventuallyEq_shift hL hr hk
    (h.support_subset isClosed_closedBall hf)).eq_of_nhds.symm

theorem coordDivergence_periodize (hL : 0 < L) (hr : r < L / 2)
    {f : V d → V d 𝕜} (hf : support f ⊆ closedBall 0 r) :
    coordDivergence (periodize L f) = periodize L (coordDivergence f) :=
  op_periodize coordDivergence_op hL hr hf

theorem curl_periodize (hL : 0 < L) (hr : r < L / 2)
    {f : R3 → V 3 𝕜} (hf : support f ⊆ closedBall 0 r) :
    curl (periodize L f) = periodize L (curl f) :=
  op_periodize curl_op hL hr hf

end RectangularTorus

end

end OAI.Analysis.Fourier
