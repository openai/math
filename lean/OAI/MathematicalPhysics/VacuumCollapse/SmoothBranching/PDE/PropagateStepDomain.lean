module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Domains of dependence bounded by level sets
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {g : V 4 → Mat 4 4} {x : V 4} {a b : ℝ} {f : V 4 → ℝ}

private lemma sublevel {v : V 4} (hx : f x ≤ a) (hf : ContinuousAt f x)
    (hf' : f x = a → DifferentiableAt ℝ f x ∧ fderiv ℝ f x v < 0) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), f (x + h • v) ≤ a := by
  have hd : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
    exact HasDerivAt.const_add x (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
  rcases hx.lt_or_eq with h | rfl
  · have ht : Tendsto (fun h : ℝ => x + h • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ((hf.tendsto.comp ht).eventually (gt_mem_nhds h)).mono fun _ hh => hh.le
  obtain ⟨hf', hlt⟩ := hf' rfl
  have hg : HasDerivAt (fun h : ℝ => f (x + h • v)) (fderiv ℝ f x v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf'.hasFDerivAt) hd
  filter_upwards [hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin]
    with h hs (hh : 0 < h)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by simpa using hs.le) (inv_pos.mpr hh))

/-- At a boundary point test positivity of the normal on future timelike vectors. -/
public lemma PastStep.sublevel (hx : f x ≤ a) (hf : ContinuousAt f x)
    (hf' : f x = a → DifferentiableAt ℝ f x ∧
      ∀ v : V 4, 0 < v 0 → bil (g x) v v < 0 → 0 < fderiv ℝ f x v) :
    PastStep g {y | f y ≤ a} x := by
  intro v ht hv
  have bound := PDE.sublevel (v := -v) hx hf fun e =>
    ⟨(hf' e).1, by simpa using (hf' e).2 v ht hv⟩
  simpa [sub_eq_add_neg] using bound

public lemma PastStep.times (hx : a < x 0) (hx' : x 0 ≤ b) :
    PastStep g {y | y 0 ∈ Icc a b} x := by
  have h : PastStep g {y | a ≤ y 0} x := of_mem_nhds
    ((continuous_apply _).continuousAt.preimage_mem_nhds (Ici_mem_nhds hx))
  refine h.inter (sublevel hx' ((continuous_apply _).continuousAt) ?_)
  have d := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt (x := x)
  refine fun _ => ⟨d.differentiableAt, fun v hv _ => ?_⟩
  exact d.fderiv.symm ▸ hv

/-- A buffer cylinder with spacelike outward crossing. -/
public lemma Depends.cylinder (R hi τ : ℝ) (g : V 4 → Mat 4 4)
    (hR : 0 < R) (bound : ∀ x, x 0 < hi → rad (sp x) = R →
      Sliced (g x) ∧ (Cone.ofSlice (g x)).temporal (grad (fun y => rad (sp y)) x)) :
    Depends g {x | x 0 < hi ∧ rad (sp x) ≤ R} {x | x 0 < τ} := by
  intro x hx
  obtain ⟨a, ha⟩ := exists_lt (min τ (x 0))
  refine ⟨{y | y 0 ∈ Icc a (x 0) ∧ rad (sp y) ≤ R}, ?_,
    ⟨right_mem_Icc.mpr (lt_min_iff.mp ha).2.le, hx.2⟩,
    fun _ hy => ⟨hy.1.2.trans_lt hx.1, hy.2⟩, a, fun y hy => ?_⟩
  · exact ((txCLE 3).symm.toHomeomorph.isCompact_preimage).mpr
      (isCompact_Icc.prod (isCompact_rad_le R))
  rcases hy.1.1.eq_or_lt with h | h
  · right
    exact h.symm.trans_lt (lt_min_iff.mp ha).1
  left
  refine .inl ⟨h, (PastStep.times h hy.1.2).inter (PastStep.sublevel hy.2 ?_ ?_)⟩
  · exact (continuous_rad.comp (txCLE 3).symm.continuous.snd).continuousAt
  · intro eq
    have d : DifferentiableAt ℝ sp y := (txCLE 3).symm.differentiableAt.snd
    refine ⟨(differentiableAt_rad (rad_pos_iff.mp (eq.symm ▸ hR))).comp y d, ?_⟩
    obtain ⟨hg, ht⟩ := bound y (hy.1.2.trans_lt hx.1) eq
    intro v h₀ hv
    rw [← grad_dot]
    exact ht v (hg.good.causal_of_time ⟨hv, h₀⟩)
      (hg.good.ne_zero ⟨hv, h₀⟩)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
