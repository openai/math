module

public import OAI.LieTheory.Langlands.SmoothDefs
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth calculus with exponential plots

A small core: plots into matrix Lie groups, functions on them with values
in normed spaces, and composition. Based on the elementary description
of a plot as locally a constant times the exponential of a smooth germ vanishing
at the point in question.
-/

@[expose] public section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
variable [IsMatrixLie G] [IsMatrixLie H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg

variable {p q : E → G} {x : E}

theorem PlotAt.exists_rep (h : PlotAt n p x) :
    ∃ u : E → LieAlg G, u x = 0 ∧ ContDiffAt ℝ n u x ∧
      ∀ᶠ y in 𝓝 x, p y = p x * exp (u y) := by
  refine ⟨_, ?_, h.2, ?_⟩
  · simp only [inv_mul_cancel, log_one]
  · have hp : Tendsto (fun y => (p x)⁻¹ * p y) (𝓝 x) (𝓝 1) := by
      simpa only [ContinuousAt, inv_mul_cancel] using h.1.const_mul (p x)⁻¹
    filter_upwards [hp.eventually eventually_exp_log] with y hy
    rw [hy, mul_inv_cancel_left]

theorem plotAt_of_rep (g : G) {u : E → LieAlg G} (h0 : u x = 0) (hu : ContDiffAt ℝ n u x)
    (h : ∀ᶠ y in 𝓝 x, p y = g * exp (u y)) : PlotAt n p x := by
  refine ⟨?_, hu.congr_of_eventuallyEq ?_⟩
  · exact ((continuous_exp.continuousAt.comp hu.continuousAt).const_mul g).congr_of_eventuallyEq h
  · have hpx : p x = g := by simpa [h0] using h.self_of_nhds
    have ht : Tendsto u (𝓝 x) (𝓝 0) := h0 ▸ hu.continuousAt
    filter_upwards [h, ht.eventually eventually_log_exp] with y hy hy'
    rw [hpx, hy, inv_mul_cancel_left, hy']

omit [IsMatrixLie G] in
theorem plotAt_const (g : G) : PlotAt n (fun _ => g) x :=
  ⟨continuousAt_const, contDiffAt_const⟩

omit [IsMatrixLie G] in
theorem PlotAt.comp {y : F} {f : F → E} (h : PlotAt n p (f y)) (hf : ContDiffAt ℝ n f y) :
    PlotAt n (fun z => p (f z)) y :=
  ⟨h.1.comp hf.continuousAt, h.2.comp _ hf⟩

omit [IsMatrixLie G] in
theorem PlotAt.of_le (h : PlotAt n p x) (hm : m ≤ n) : PlotAt m p x :=
  ⟨h.1, h.2.of_le hm⟩

omit [IsMatrixLie G] in
theorem PlotAt.congr_of_eventuallyEq (h : PlotAt n p x) (heq : q =ᶠ[𝓝 x] p) :
    PlotAt n q x := by
  refine ⟨h.1.congr_of_eventuallyEq heq, h.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [heq] with y hy
  rw [heq.eq_of_nhds, hy]

theorem plotAt_exp {X : LieAlg G} : PlotAt n exp X :=
  ⟨continuous_exp.continuousAt, (contDiffAt_bch_left X).of_le le_top⟩

theorem PlotAt.map (h : PlotAt n p x) (f : G →ₜ* H) : PlotAt n (fun y => f (p y)) x := by
  obtain ⟨u, hu0, hu, he⟩ := h.exists_rep
  refine plotAt_of_rep (f (p x)) (u := fun y => LieAlg.map f (u y)) ?_ ?_ ?_
  · rw [hu0, map_zero]
  · exact ((LieAlg.map f).toLinearMap.toContinuousLinearMap.contDiff.contDiffAt).comp _ hu
  · filter_upwards [he] with y hy
    rw [hy, map_mul, exp_map]

omit [IsMatrixLie G] in
private theorem contDiffAt_Ad (g : G) {u : E → LieAlg G} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => Ad g (u y)) x :=
  ((Ad g).toLinearEquiv.toLinearMap.toContinuousLinearMap.contDiff.contDiffAt).comp _ hu

theorem PlotAt.inv (h : PlotAt n p x) : PlotAt n (fun y => (p y)⁻¹) x := by
  obtain ⟨u, hu0, hu, he⟩ := h.exists_rep
  refine plotAt_of_rep (p x)⁻¹ ?_ (contDiffAt_Ad (p x) hu.neg) ?_
  · rw [hu0, neg_zero, map_zero]
  · filter_upwards [he] with y hy
    rw [hy, mul_inv_rev, exp_Ad, exp_neg, mul_assoc (p x), inv_mul_cancel_left]

theorem PlotAt.mul (h : PlotAt n p x) (k : PlotAt n q x) :
    PlotAt n (fun y => p y * q y) x := by
  obtain ⟨u, hu0, hu, he⟩ := h.exists_rep
  obtain ⟨v, hv0, hv, hf⟩ := k.exists_rep
  let a y := Ad (q x)⁻¹ (u y)
  have ha : ContDiffAt ℝ n a x := contDiffAt_Ad _ hu
  have ha0 : a x = 0 := by simp only [a, hu0, map_zero]
  refine ⟨h.1.mul k.1, ?_⟩
  have hb : ContDiffAt ℝ n (fun z : LieAlg G × LieAlg G => log (exp z.1 * exp z.2)) (a x, v x) := by
    rw [ha0, hv0]
    exact contDiffAt_bch.of_le le_top
  refine (hb.comp x (ha.prodMk hv)).congr_of_eventuallyEq ?_
  filter_upwards [he, hf] with y hy hy'
  simp [a, exp_Ad, hy, hy', mul_assoc]

theorem plotAt_coord (g : G) (X : LieAlg G) :
    PlotAt n (fun Y => g * exp Y) X :=
  (plotAt_const g).mul plotAt_exp

omit [IsMatrixLie G] in
theorem IsC.isCAt {f : G → F} (h : IsC n f) (g : G) : IsCAt n f g :=
  (h g).contDiffAt

/-- Smoothness in a single exponential chart composes with plots. -/
theorem IsCAt.comp_plotAt {f : G → F} (h : IsCAt n f (p x)) (hp : PlotAt n p x) :
    ContDiffAt ℝ n (fun y => f (p y)) x := by
  obtain ⟨u, hu0, hu, he⟩ := hp.exists_rep
  unfold IsCAt at h
  rw [← hu0] at h
  refine (h.comp x hu).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy using congrArg f hy

theorem IsC.comp_plotAt {f : G → F} (h : IsC n f) (hp : PlotAt n p x) :
    ContDiffAt ℝ n (fun y => f (p y)) x :=
  (h.isCAt _).comp_plotAt hp

theorem isC_iff_isCAt {f : G → F} : IsC n f ↔ ∀ g, IsCAt n f g :=
  ⟨fun h => h.isCAt, fun h g =>
    contDiff_iff_contDiffAt.mpr fun X => (h _).comp_plotAt (plotAt_coord g X)⟩

theorem IsCAt.continuousAt {f : G → F} {g : G} (h : IsCAt n f g) :
    ContinuousAt f g := by
  have hp : Tendsto (fun y => g⁻¹ * y) (𝓝 g) (𝓝 1) := by
    rw [← inv_mul_cancel g]
    exact (continuous_const.mul continuous_id).tendsto g
  have ht : Tendsto (fun y => log (g⁻¹ * y)) (𝓝 g) (𝓝 0) := by
    exact tendsto_log.comp hp
  have hf : Tendsto (fun X => f (g * exp X)) (𝓝 0) (𝓝 (f g)) := by
    unfold IsCAt at h
    simpa only [ContinuousAt, exp_zero, mul_one] using h.continuousAt
  refine (hf.comp ht).congr' ?_
  filter_upwards [hp.eventually eventually_exp_log] with y hy
  rw [Function.comp_apply, hy, mul_inv_cancel_left]

theorem IsC.continuous {f : G → F} (h : IsC n f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun g => (h.isCAt g).continuousAt

end OAI.LieTheory.Langlands
