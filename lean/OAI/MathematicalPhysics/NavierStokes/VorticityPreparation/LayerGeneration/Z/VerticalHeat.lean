module

public import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic
public import OAI.Analysis.HeatKernel.BoundedUniformContinuity
public import OAI.Analysis.Calculus.JointSpatial.Calculus
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame
import OAI.Analysis.Calculus.JetBounds.BoundedUniformContinuity
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.VectorCalculus.MatrixIdentities
import OAI.Analysis.Calculus.JointSpatial.TimeDependence
import OAI.Analysis.MaximumPrinciple.Scalar

/-!
# Vertical heat: from short averages to jets

Here is the property we need of one-dimensional vertical heat. In contrast to
graph propagation, everything is measured on the *final* diffusive scale.

Suppose:
* the equation is very accurate (in value),
* diffusivity ample in total,
* initial state small on average on short intervals,
* final state has controlled jets.

Then final state has small jets on this scale. We allow very expensive
budgets by comparison with the target smallness – so just estimating
value to this smallness and interpolating is **not** sufficient.

Instead, we first compare with exact heat, then use the smallness
hypothesis there – via translations by a short slot. Smoothing
saves us from interpolating across mismatched budgets.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial OAI.Analysis.HeatKernel
open OAI.Analysis.MaximumPrinciple OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Z.VerticalHeat

open Set Filter Metric VortexLayer
open scoped ContDiff Topology FastVector

/-- Space for vertical heat. -/
abbrev Y := V 1

abbrev Field := ℝ → Y → GS

structure Timing where
  a : ℝ
  b : ℝ
  σ : ℝ → ℝ

def Timing.I (s : Timing) := Icc s.a s.b

structure Healthy (p : TierBudgets) (s : Timing) : Prop where
  time : s.a ≤ s.b
  len : s.b - s.a ≤ 1
  cont : ContinuousOn s.σ s.I
  speed : ∀ t ∈ s.I, s.σ t ∈ Icc 0 (p.tierBudget 176000)
  total : (p.tierBudget 176000)⁻¹ ≤ ∫ t in s.a..s.b, s.σ t

def patch (B : ℝ) : Set Y := {x | ‖x‖ ≤ B}

/-- Vertical heat with a scalar time-dependent diffusivity and residual in value. -/
structure Diffuses (s : Timing) (B R : ℝ) (u : Field) : Prop where
  cx : SpatialContDiffOn 2 u (s.I ×ˢ patch B)
  deriv : ∀ t ∈ Ico s.a s.b, ∀ x ∈ patch B, ∃ e : GS,
    ‖e‖ ≤ R ∧ HasDerivWithinAt (fun a => u a x) (s.σ t • coordLaplacian (u t) x + e) (Ici t) t

def wide (p : TierBudgets) := p.V ^ (1e-8:ℝ)
def slot (p : TierBudgets) := p.V ^ (-1e-6:ℝ)
def residual (p : TierBudgets) := p.V ^ (-1e-7:ℝ)

attribute [trop_rule] wide.eq_1 slot.eq_1 residual.eq_1

/-- Read the equation here, shifted in final diffusive units. -/
def tap (p : TierBudgets) (x : Y) (r : ℝ) : Y :=
  x + (slot p * r) • unitVec 0

structure Conditions (p : TierBudgets) (q : ℕ) (s : Timing) (u : Field) : Prop
    extends Healthy p s where
  eqn : Diffuses s (4 * wide p) (residual p) u
  size : ∀ t ∈ s.I, ∀ x ∈ patch (4 * wide p), ‖u t x‖ ≤ p.E ^ 600
  start : ∀ x ∈ patch (3 * wide p),
    ‖∫ r in 0..1, u s.a (tap p x r)‖ ≤ p.D ^ (0.38:ℝ)
  final : JetBoundOn (2*q) 1 1 (u s.b) (patch (4 * wide p)) (p.E ^ 600)

/-- Main estimate on this interval. -/
def Criterion (p : TierBudgets) (q : ℕ) :=
  ∀ {s u}, Conditions p q s u → JetBoundAt q 1 1 (u s.b) 0 (p.D ^ (0.25:ℝ))

lemma patch_ball (B : ℝ) : patch B = closedBall 0 B := by
  ext; simp [patch]

lemma compact_patch (B : ℝ) : IsCompact (patch B) :=
  patch_ball B ▸ isCompact_closedBall _ _

lemma patch_mono {B B' : ℝ} (h : B ≤ B') : patch B ⊆ patch B' :=
  fun _ hx => le_trans hx h

variable {p : TierBudgets} {s : Timing}

lemma Healthy.left (h : Healthy p s) : s.a ∈ s.I := left_mem_Icc.mpr h.time

lemma Healthy.right (h : Healthy p s) : s.b ∈ s.I := right_mem_Icc.mpr h.time

lemma tap_short (p : TierBudgets) (x : Y) {r} (hr : r ∈ Icc (0:ℝ) 1) :
    ‖tap p x r - x‖ ≤ slot p := by
  rw [tap, add_sub_cancel_left, norm_smul, norm_unitVec]
  payfund [hr.1, hr.2]

lemma tap_mem {x} (hx : x ∈ patch (3 * wide p)) {r} (hr : r ∈ Icc (0:ℝ) 1) :
    tap p x r ∈ patch (4 * wide p) :=
  (norm_le_norm_sub_add _ x).trans ((add_le_add
    ((tap_short p x hr).trans (show slot p ≤ wide p by payfund [])) (show ‖x‖ ≤ _ from hx)).trans
    (le_of_eq (by ring)))

/-! ## Compare to zero on a wide patch -/

open Parabolic in
open scoped RealInnerProductSpace in
private lemma Diffuses.bound {R : ℝ} {v : Field}
    (h : Diffuses s (wide p) R v) (hr : R ≤ residual p) (hs : Healthy p s)
    (start : ∀ x ∈ patch (wide p), v s.a x = 0)
    (size : ∀ t ∈ s.I, ∀ x ∈ patch (wide p), ‖v t x‖ ≤ 2 * p.E ^ 600)
    {x} (hx : x ∈ patch 1) :
    ‖v s.b x‖ ≤ p.V ^ (-1e-9 : ℝ) := by
  have wide_pos : 0 < wide p := by payfund []
  have ball : Patch (roundGauge (wide p)) (p.tierBudget 176000)
      (p.tierBudget 176000 ^ 512) (p.tierBudget 176000) (patch (wide p)) x := by
    refine ⟨⟨by payfund [], le_rfl, le_rfl⟩, compact_patch _, fun y hy => ?_⟩
    rw [norm_roundGauge wide_pos] at hy
    exact (norm_le_norm_sub_add y x).trans (by payfund [hy, show ‖x‖ ≤ 1 from hx])
  have bud : 2 * p.E ^ 600 ≤ p.V ^ (-1e-8 : ℝ) * Real.exp (16 * p.tierBudget 176000) := by
    payfund [p.bond_eq 176000]
  have pos : 0 ≤ p.V ^ (-1e-8 : ℝ) := by payfund []
  have cost : Real.exp (1 * (s.b - s.a)) ≤ 3 := by
    rw [one_mul]
    exact (Real.exp_le_exp.mpr hs.len).trans Real.exp_one_lt_three.le
  refine (ball.comparison zero_le_one pos h.cx (fun t ht y hy => (size t ht y hy).trans bud)
    (fun y hy => by simpa [start y hy] using pos) ?_ hs.right).trans (by payfund [cost])
  intro t ht y near high test
  have hy := near (mem_near ..)
  obtain ⟨e, he, de⟩ := h.deriv t ht y hy
  refine ⟨_, de, ?_⟩
  rw [inner_add_right, real_inner_smul_right, coordLaplacian,
    Fin.sum_univ_one, partialDeriv_partialDeriv_eq_fderiv _ _
    (h.cx.smooth ⟨Ico_subset_Icc_self ht, hy⟩)]
  have top := test.heat (unitVec 0) (by
    rw [norm_roundGauge wide_pos, norm_unitVec]
    payfund [])
  rw [heatTest] at top
  obtain ⟨lo, hi⟩ := hs.speed t (Ico_subset_Icc_self ht)
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg _)).trans top) lo) (real_inner_le_norm ..)).trans_lt ?_
  payfund [he, hr, lo, hi, high]

/-! ## Bounded C² extensions of translated initial data, continuous in a weaker norm -/

private lemma bounce (W : ℝ) (hW : 0 < W) :
    ∃ b : Y → Y, BoundedContDiff 2 b ∧ (∀ x, b x ∈ patch (3*W)) ∧ ∀ x ∈ patch W, b x = x := by
  have gap : W < 3*W := by linarith
  let b : Y → Y := fun x => cutBall 0 W (3*W) x • x
  refine ⟨b, contDiff_bc
    ((contDiff_cutBall.of_le (nat_le_infty 2)).smul contDiff_id)
    ((hasCompactSupport_cutBall hW.le gap).smul_right), fun x => ?_, fun x hx => ?_⟩
  · change ‖cutBall 0 W (3*W) x • x‖ ≤ 3*W
    rcases le_total (3*W) ‖x‖ with hx|hx
    · rw [cutBall_zero hW.le gap (by simpa using hx), zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_of_nonneg cutBall_nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) cutBall_le_one).trans hx
  · simp only [b, cutBall_one gap (show dist x 0 ≤ W by rwa [dist_zero_right]), one_smul]

variable {q : ℕ} {u : Field}

private lemma launch (h : Conditions p q s u)
    {b : Y → Y} (hb : BoundedContDiff 2 b) (range : ∀ x, b x ∈ patch (3*wide p)) :
    ∃ g : ℝ → BUC 0 Y GS, ContinuousOn g (Icc 0 1) ∧
      ∀ r ∈ Icc (0:ℝ) 1, BoundedContDiff 2 (g r) ∧ ∀ x, g r x = u s.a (tap p (b x) r) := by
  have init := bcOn_of_compact (compact_patch _) (fun _ hx => h.eqn.cx.smooth ⟨h.left, hx⟩)
  have ex r (hr : r ∈ Icc (0:ℝ) 1) :
      ∃ f : BUC 0 Y GS, BoundedContDiff 2 f ∧ ∀ x, f x = u s.a (tap p (b x) r) := by
    have bc : BoundedContDiff 2 (fun x => u s.a (tap p (b x) r)) :=
      init.comp (hb.add (.const _)) (fun _ _ => tap_mem (range _) hr)
    exact ⟨BUC.ofBC (bc.order (by decide)), bc, fun _ => rfl⟩
  choose! g hg using ex
  refine ⟨g, fun r hr => Metric.continuousWithinAt_iff'.mpr fun ε hε => ?_, hg⟩
  have hc : ContinuousOn (Function.uncurry (fun z x => u s.a (tap p x z)))
      (Icc 0 1 ×ˢ patch (3*wide p)) :=
    h.eqn.cx.continuousOn.comp
      (continuousOn_const.prodMk (by fun_prop))
      (fun _ hz => ⟨h.left, tap_mem hz.2 hz.1⟩)
  obtain ⟨w, hw, test⟩ := (compact_patch _).mem_uniformity_of_prod hc hr
    (dist_mem_uniformity (half_pos hε))
  filter_upwards [hw, self_mem_nhdsWithin] with z hz hz'
  refine lt_of_le_of_lt (BUC.dist_le_iff.mpr fun x => ?_) (half_lt_self hε)
  rw [djet_zero_order, (hg _ hz').2, (hg _ hr).2]
  exact le_of_lt (test _ hz _ (range _))

/-! ## Exact heat -/
section
def Timing.duration (s : Timing) (t : ℝ) := ∫ r in s.a..t, s.σ r

variable (h : Healthy p s)

include h

private lemma deriv {t} (ht : t ∈ s.I) :
    HasDerivWithinAt s.duration (s.σ t) s.I t :=
  hasDerivWithinAt_primitive ordConnected_Icc h.cont h.left ht

private lemma psd {t} (ht : t ∈ s.I) :
    0 ≤ s.duration t • (1 : Mat 1 1) :=
  psd_smul (by simpa using psd_mul_transp (1 : Mat 1 1))
    (intervalIntegral.integral_nonneg ht.1 fun _ hr =>
      (h.speed _ ⟨hr.1, hr.2.trans ht.2⟩).1)

private lemma heat {g : Y → GS} (hg : BoundedContDiff 2 g) (B : ℝ) :
    Diffuses s B 0 (fun t => anisoHeat (s.duration t • 1) g) where
  cx := (cx_anisoHeat hg ((show ContinuousOn s.duration s.I from
    fun _ ht => (deriv h ht).continuousWithinAt).smul continuousOn_const)
    (fun _ ht => psd h ht)).mono (prod_mono .rfl (subset_univ _))
  deriv t ht x _ := by
    refine ⟨0, by simp, ?_⟩
    rw [add_zero]
    have ht' : t ∈ s.I := Ico_subset_Icc_self ht
    have d := hasDeriv_anisoHeat hg ht' ((deriv h ht').smul_const 1) (fun _ hr => psd h hr) x
    simpa only [coordLaplacian, matrixLap, Fin.sum_univ_one,
      mentry_smul, mentry_one, ↓reduceIte, mul_one]
      using d.mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))

omit h

private lemma charge (i : ℕ) :
    ∀ᶠ p in funded, ∀ (T : ℝ), (p.tierBudget 176000)⁻¹ ≤ T →
      ∀ (f : Y → GS), Continuous f → (∀ x, ‖f x‖ ≤ p.D ^ (0.38:ℝ)) →
        ∀ x, ‖iteratedFDeriv ℝ i (anisoHeat (T • 1) f) x‖ ≤ p.D ^ (0.35:ℝ) := by
  obtain ⟨C, c, price⟩ := iteratedFDeriv_anisoHeat_le (d := 1) (E := GS) i
  filter_upwards [pennies C, steep i] with p pc st T t f hf size x
  have le : ((Real.sqrt T)^i)⁻¹ ≤ p.tierBudget 176001 := by
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (by positivity)
      (show (Real.sqrt T)⁻¹ ≤ p.tierBudget 176000 by payfund [t]) i).trans ?_
    simpa using st 176000 176001 (by decide)
  refine (price hf size (show 0 < T by payfund [t]) le_rfl x).trans ?_
  payfund [pc, c, le, show 0 ≤ ((Real.sqrt T)^i)⁻¹ by positivity]

end

lemma Diffuses.sub {B R R' : ℝ} {u v}
    (h : Diffuses s B R u) (h' : Diffuses s B R' v) :
    Diffuses s B (R+R') (u-v) := by
  refine ⟨h.cx.sub h'.cx, fun t ht x hx => ?_⟩
  obtain ⟨e, le, d⟩ := h.deriv _ ht _ hx
  obtain ⟨e', le', d'⟩ := h'.deriv _ ht _ hx
  refine ⟨_, (norm_sub_le ..).trans (add_le_add le le'), ?_⟩
  have m : (t, x) ∈ s.I ×ˢ patch B := ⟨Ico_subset_Icc_self ht, hx⟩
  rw [show (u-v) t = fun y => u t y - v t y from rfl,
    coordLaplacian_sub (h.cx.smooth m) (h'.cx.smooth m), smul_sub, sub_add_sub_comm]
  exact d.sub d'

/-- Exact heat from any shift agrees up to small residual. -/
private lemma comparison (h : Conditions p q s u) (hq : 1 ≤ q)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    {g : Y → GS} (hg : BoundedContDiff 2 g) (size : ∀ x, ‖g x‖ ≤ p.E ^ 600)
    (start : ∀ x ∈ patch (wide p), g x = u s.a (tap p x r))
    (x : Y) (hx : x ∈ patch 1) :
    ‖u s.b x - anisoHeat (s.duration s.b • 1) g x‖ ≤ p.V ^ (-1e-10:ℝ) := by
  have hx' := patch_mono (B' := wide p) (by payfund []) hx
  have mem {y} (hy : y ∈ patch (wide p)) :=
    tap_mem (p := p) (patch_mono (by payfund []) hy) hr
  have d : Diffuses s (wide p) (residual p) (fun t y => u t (tap p y r)) := by
    refine ⟨h.eqn.cx.comp (cxOn_id.add (cxOn_const _)) (fun _ hm => ⟨hm.1, mem hm.2⟩),
      fun t ht y hy => ?_⟩
    unfold tap
    rw [coordLaplacian_comp_add_right]
    exact h.eqn.deriv _ ht _ (mem hy)
  have moved : ‖u s.b x - u s.b (tap p x r)‖ ≤ residual p := by
    rw [norm_sub_rev]
    have convex : Convex ℝ (patch (4 * wide p)) := by rw [patch_ball]; exact convex_closedBall ..
    refine (h.final.norm_sub_le_unit (by omega) convex
      (mem hx') (patch_mono (by payfund []) hx)).trans ?_
    payfund [tap_short p x hr]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u s.b (tap p x r)) _).trans ?_
  refine (add_le_add moved
    ((d.sub (heat h.toHealthy hg _)).bound (by simp) h.toHealthy ?_ ?_ hx)).trans ?_
  · intro y hy
    simp only [Pi.sub_apply, Timing.duration, intervalIntegral.integral_same, zero_smul,
      anisoHeat_zero, start y hy, sub_self]
  · intro t ht y hy
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (h.size t ht _ (mem hy))
      (norm_anisoHeat_le size _ _))
  · payfund []

open intervalIntegral
open _root_.MeasureTheory (volume)

/-- Vertical heat smoothing from small local means. -/
theorem criterion (q : ℕ) (hq : 1 ≤ q) :
    ∀ᶠ p in funded, Criterion p q := by
  filter_upwards [pennies (interpCost 1 ^ (2*q)), pennies ((2*q:ℕ)+1),
    eventually_all.mpr (fun i : Fin (2*q+1) => charge i)]
    with p cost cash bill s u h
  obtain ⟨b, hb, range, id⟩ := bounce (wide p) (by payfund [])
  obtain ⟨g, hc, hg⟩ := launch h hb range
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  let G := ∫ r in 0..1, g r
  have small (x) : ‖G x‖ ≤ p.D ^ (0.38:ℝ) := by
    have eq : G x = ∫ r in 0..1, u s.a (tap p (b x) r) :=
      ((BUC.evalCLM ℝ x).intervalIntegral_comp_comm hi).symm.trans
        (intervalIntegral.integral_congr fun r hr => (hg r (by simpa using hr)).2 x)
    rw [eq]
    exact h.start _ (range x)
  let T := s.duration s.b
  have total : (p.tierBudget 176000)⁻¹ ≤ T := h.total
  have pos : 0 < T := by payfund [total]
  let w (F : BUC 0 Y GS) := anisoHeat (T • 1) F

  -- Comparison, applied then averaged in r.
  have close (x : Y) (hx : x ∈ patch 1) : ‖u s.b x - w G x‖ ≤ p.V ^ (-1e-10:ℝ) := by
    let L : BUC 0 Y GS →L[ℝ] GS := (BUC.evalCLM ℝ x).comp (heatBUC 0 0 T)
    have eval (F) : L F = w F x := by
      change heatBUC _ _ _ F x = anisoHeat _ F x
      rw [coe_heatBUC _ (by simpa using pos), anisoHeat_scalar F.bc pos.le]
    have eq : u s.b x - w G x = ∫ r in 0..1, u s.b x - L (g r) := by
      rw [intervalIntegral.integral_sub (g := fun r => L (g r)) intervalIntegrable_const
        ((L.continuous.comp_continuousOn hc).intervalIntegrable_of_Icc zero_le_one),
        L.intervalIntegral_comp_comm hi, eval, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [eq]
    apply le_trans (norm_integral_le_of_norm_le_const (C := p.V ^ (-1e-10:ℝ)) ?_) (by simp)
    intro r hr
    have hr' := Ioc_subset_Icc_self (show r ∈ Ioc 0 1 by simpa using hr)
    rw [eval]
    obtain ⟨bc, hg'⟩ := hg r hr'
    refine comparison h hq hr' bc (fun y => ?_) ?_ x hx
    · rw [hg']
      exact h.size _ h.left _ (tap_mem (range y) hr')
    · exact fun y hy => by rw [hg', id y hy]

  -- Exact heat smoothing on averaged data.
  have low : JetBoundOn (2*q) 1 1 (w G) univ (p.D ^ (0.34:ℝ)) := by
    intro x _
    have smooth := contDiff_anisoHeat G.bc pos le_rfl
    exact (jetAt_unit (smooth.contDiffAt.of_le (nat_le_infty _))
      (fun i hi => bill ⟨i, by omega⟩ _ total _ G.continuous small x)).weaken (by payfund [cash])

  -- Interpolate the difference to this controlled field rather than to zero.
  have jet := (h.final.sub (low.subset (subset_univ _))).subset
    (show closedBall 0 1 ⊆ patch (4*wide p) by rw [← patch_ball]; exact patch_mono (by payfund []))
  have j := jet.interp_half zero_lt_one (by rw [← patch_ball]; exact close)
  have exactJet := (low 0 trivial).order (show q ≤ 2*q by omega)
  refine ((j.add exactJet).weaken ?_).congr (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
  payfund [cost, show 0 ≤ interpCost 1 ^ (2*q) from pow_nonneg (interpCost_pos 1).le _]

end VorticityPreparation.LayerGeneration.Z.VerticalHeat

end

end OAI.MathematicalPhysics.NavierStokes
