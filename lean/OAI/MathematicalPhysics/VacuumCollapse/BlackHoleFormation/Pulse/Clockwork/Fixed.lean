module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Uniform implicit correction

We will solve for a small vector `a` by a map `q` even in `a` at every center.
The parameters are topological (later: Schwartz news). This is all we need:

* For centers in a compact set, the contraction ball works uniformly.
* Testing by any smooth plot, ordinary IFT ensures smooth dependence.

Thus no implicit-function theorem for Fréchet spaces is involved.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

open Metric
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A locally nondegenerate fixed point, singled out by an open ball test. -/
structure Pick (q : V → V) (r : ℝ) (a : V) : Prop where
  mem : a ∈ ball 0 r
  eq : q a = a
  small : ‖fderiv ℝ q a‖ < 1
  unique {b} : b ∈ ball 0 r → q b = b → b = a

private lemma even_fderiv {q : V → V} (h : DifferentiableAt ℝ q 0)
    (he : ∀ a, q (-a) = q a) : fderiv ℝ q 0 = 0 := by
  have := h.hasFDerivAt
  rw [← neg_zero (G := V)] at this
  have e := this.comp (0 : V) (hasFDerivAt_id (𝕜 := ℝ) _).neg
  simp [Function.comp_def, he] at e
  have h2 : (2 : ℝ) • fderiv ℝ q 0 = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact e.unique h.hasFDerivAt
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

variable [CompleteSpace V]

private lemma pick_half {r : ℝ} (hr : 0 < r) {q : V → V} (hq : Differentiable ℝ q)
    (h0 : ‖q 0‖ < r / 2) (hd : ∀ b ∈ closedBall 0 r, ‖fderiv ℝ q b‖ < 1 / 2) :
    ∃ a, Pick q r a := by
  let K := closedBall (0 : V) r
  let k : ℝ≥0 := ⟨1/2, by norm_num⟩
  have z : (0 : V) ∈ K := mem_closedBall_self hr.le
  have lip : LipschitzOnWith k q K :=
    (convex_closedBall ..).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hq x) (fun x hx => NNReal.coe_le_coe.mp (hd x hx).le)
  have go : MapsTo q K (ball 0 r) := by
    intro x hx
    apply (dist_triangle (q x) (q 0) 0).trans_lt
    rw [dist_zero_right]
    have h : dist (q x) (q 0) ≤ 1/2 * dist x 0 := lip.dist_le_mul x hx 0 z
    linarith [mem_closedBall.mp hx]
  have go' := go.mono_right ball_subset_closedBall
  have : CompleteSpace K := isClosed_closedBall.completeSpace_coe
  have : Nonempty K := ⟨⟨_, z⟩⟩
  have ct : ContractingWith k go'.restrict :=
    ⟨NNReal.coe_lt_coe.mp (by change (1/2 : ℝ) < 1; norm_num), lip.to_restrict⟩
  let a := ct.fixedPoint _
  have e : q a = a := congrArg Subtype.val ct.fixedPoint_isFixedPt
  refine ⟨a, e ▸ go a.property, e, (hd a a.property).trans (by norm_num), fun {b} hb eq => ?_⟩
  have : (⟨b, ball_subset_closedBall hb⟩ : K) = a := ct.fixedPoint_unique (Subtype.ext eq)
  exact congrArg Subtype.val this

/-- Uniform small-ball selection. `W` can impose ancillary neighborhood
conditions (later: positivity for every angle). -/
lemma pick_near {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (q : X → V → V) (hd : ∀ x, Differentiable ℝ (q x))
    (hc : Continuous (fun x => q x 0))
    (hc' : Continuous (fun p : X × V => fderiv ℝ (q p.1) p.2))
    (he : ∀ x ∈ K, q x 0 = 0 ∧ ∀ a, q x (-a) = q x a)
    {W : Set (X × V)} (hW : ∀ x ∈ K, W ∈ 𝓝 (x, 0)) :
    ∃ (r : ℝ) (_ : 0 < r) (D : Set X) (_ : IsOpen D) (_ : K ⊆ D) (a : X → V),
      ∀ x ∈ D, Pick (q x) r (a x) ∧ ∀ b ∈ ball 0 r, (x, b) ∈ W := by
  obtain ⟨U, V', hU, hV, subU, subV, h⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : V)))
    ((isOpen_interior (s := W)).inter
      (isOpen_lt hc'.norm (continuous_const (y := 1/2)))) (by
        rintro ⟨x, b⟩ ⟨hx, rfl : b = 0⟩
        refine ⟨mem_interior_iff_mem_nhds.mpr (hW x hx), ?_⟩
        change ‖fderiv ℝ (q x) 0‖ < 1/2
        rw [even_fderiv (hd x 0) (he x hx).2, norm_zero]
        norm_num)
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (subV rfl))
  let D := U ∩ {x | ‖q x 0‖ < r / 2}
  refine ⟨r, hr, D, hU.inter (isOpen_lt hc.norm continuous_const), ?_, ?_⟩
  · intro x hx
    refine ⟨subU hx, ?_⟩
    change ‖q x 0‖ < r / 2
    rw [(he x hx).1, norm_zero]
    exact half_pos hr
  · have : ∀ x ∈ D, ∃ b, Pick (q x) r b :=
      fun x hx => pick_half hr (hd x) hx.2 fun b hb => (@h (x, b) ⟨hx.1, sub hb⟩).2
    choose! a ha using this
    exact ⟨a, fun x hx => ⟨ha x hx, fun b hb =>
      interior_subset (h ⟨hx.1, sub (ball_subset_closedBall hb)⟩).1⟩⟩

lemma pick_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) (q : E → V → V)
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (U ×ˢ univ))
    {r : ℝ} {a : E → V} (ha : ∀ x ∈ U, Pick (q x) r (a x)) :
    ContDiffOn ℝ ∞ a U := by
  intro x hx
  let b := a x
  have p := ha x hx
  let F (y : E × V) := y.2 - q y.1 y.2
  have e : F (x, b) = 0 := sub_eq_zero.mpr p.eq.symm
  have hxq : ContDiffAt ℝ ∞ (Function.uncurry q) (x, b) :=
    hq.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
  have cd : ContDiffAt ℝ ∞ F (x, b) := contDiffAt_snd.sub hxq
  have k : (∞ : ℕ∞ω) ≠ 0 := by simp
  have i : (fderiv ℝ F (x, b) ∘L .inr ℝ E V).IsInvertible := by
    have hqx : ContDiffAt ℝ ∞ (q x) b :=
      hxq.comp b (contDiffAt_const.prodMk contDiffAt_id)
    rw [((cd.differentiableAt k).hasFDerivAt.comp b
      (hasFDerivAt_prodMk_right x b)).unique
        ((hasFDerivAt_id _).sub (hqx.differentiableAt k).hasFDerivAt)]
    exact ⟨.ofUnit (.oneSub _ p.small), rfl⟩
  have ci := cd.contDiffAt_implicitFunction k i
  refine (ci.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [cd.eventually_apply_implicitFunction k i, hU.mem_nhds hx,
    ci.continuousAt.eventually (isOpen_ball.mem_nhds (by
      rw [cd.implicitFunction_apply_self]; exact p.mem))] with y hy hyU hmem
  exact ((ha y hyU).unique hmem (sub_eq_zero.mp (hy.trans e)).symm).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Clockwork
