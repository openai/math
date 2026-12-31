module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.API
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Pullback of angular tensors

Algebraic and profile properties. The seminorm and support estimates are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.News SmoothBranching.NP Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

lemma smooth_ext {f g : News} (hf : Smooth f) (hg : Smooth g) (e : EqOn f g cyl) :
    f = g := by
  funext p
  by_cases hp : sp p = 0
  · rw [← tx_sp p, hp, hf.zero, hg.zero]
  · rw [hf.degree p, hg.degree p]
    exact e (toCyl_mem hp)

namespace Label
open SmoothBranching.Extensions
variable (l : Label)

/-- Pullback on the sphere. -/
def act (n : V 3) (A : Mat 3 3) : Mat 3 3 := l.J n * A * (l.J n)ᵀ

/-- Pullback of news, normalized off the cylinder. -/
def pull (f : News) : News := fun p =>
  if sp p = 0 then 0 else l.act (sp (toCyl p)) (f (l.map (toCyl p)))

variable {p : V 4} {n : V 3}

lemma pull_germ (f : News) (hp : p ∈ cyl) :
    l.pull f =ᶠ[𝓝 p] (fun p => l.act (sp (toCyl p)) (f (l.map (toCyl p)))) :=
  (continuous_sp.continuousAt.eventually_ne (cyl_sp_ne hp)).mono fun _ h => ite_eq_right h

lemma pull_eq (f : News) (hp : p ∈ cyl) :
    l.pull f p = l.act (sp p) (f (l.map p)) := by
  rw [(l.pull_germ f hp).eq_of_nhds, toCyl_eq hp]

lemma pull_tx (f : News) (hn : n ∈ sky) (t : ℝ) :
    l.pull f (tx t n) = l.act n (f (tx (l.b n * t + l.c n) (l.ψ n))) := by
  rw [l.pull_eq f (tx_mem_cyl.mpr hn), l.map_tx, sp_tx]

def actL (n : V 3) : Mat 3 3 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := l.act n
      map_add' := fun _ _ => by simp only [act, mul_add, add_mul]
      map_smul' := fun _ _ => by rw [act, Matrix.mul_smul, Matrix.smul_mul]; rfl }

lemma act_zero (n : V 3) : l.act n 0 = 0 := map_zero (l.actL n)

lemma pull_sub (f g : News) : l.pull (f - g) = l.pull f - l.pull g := by
  funext p
  rw [Pi.sub_apply]
  unfold pull
  split
  · rw [sub_self]
  · exact map_sub (l.actL _) _ _

lemma continuous_pull : Continuous l.pull := by
  apply continuous_pi
  intro p
  unfold pull
  split
  · exact continuous_const
  · exact (l.actL _).continuous.comp (continuous_apply _)

lemma act_symm {A} (h : Matrix.IsSymm A) (n : V 3) : (l.act n A).IsSymm := by
  rw [Matrix.IsSymm, act, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      h, mul_assoc]

lemma act_tangent (A) (hn : n ∈ sky) : l.act n A *ᵥ n = 0 := by
  rw [act, ← Matrix.mulVec_mulVec, l.Jt_radial hn, Matrix.mulVec_zero]

lemma cd_pull {f : News} (hf : ∀ p ∈ cyl, ContDiffAt ℝ ∞ f p)
    (hp : p ∈ cyl) : ContDiffAt ℝ ∞ (l.pull f) p := by
  suffices h : ContDiffAt ℝ ∞ (fun q => l.act (sp q) (f (l.map q))) (toCyl p) from
    (h.comp p (cd_toCyl (cyl_sp_ne hp))).congr_of_eventuallyEq (l.pull_germ f hp)
  rw [toCyl_eq hp]
  have hj := (l.cd_J hp).comp p contDiff_sp.contDiffAt
  exact (hj.matrix_mul ((hf _ (l.mem hp)).comp p (l.cd hp))).matrix_mul hj.matrix_transpose

open MeasureTheory

lemma pull_memory {f : News} (hf : Smooth f) (hc : CompactTime f) (hn : n ∈ sky) :
    News.memory (l.pull f) n = l.a n • l.act n (News.memory f (l.ψ n)) := by
  have hψ := l.sky_ψ.1 hn
  have hi : Integrable (fun t => f (tx t (l.ψ n))) := by
    have hg : Continuous (fun t => f (tx t (l.ψ n))) :=
      continuous_iff_continuousAt.mpr fun _ =>
        (hf.angular _ (tx_mem_cyl.mpr hψ)).cd.continuousAt.comp
          (f := fun t => tx t (l.ψ n)) (hasDerivAt_tx_left' ..).continuousAt
    obtain ⟨R, hR⟩ := hc
    refine hg.integrable_of_hasCompactSupport
      (.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht => abs_le.mp ?_)
    exact le_of_not_gt fun h => ht (hR _ h.le)
  let g := fun t => l.act n (f (tx t (l.ψ n)))
  have e : (fun t => l.pull f (tx t n)) = (fun t => g (l.b n * t + l.c n)) :=
    funext (l.pull_tx f hn)
  rw [News.memory, e, Measure.integral_comp_mul_left (fun t => g (t + l.c n)),
      integral_add_right_eq_self g, abs_of_pos (inv_pos.mpr (l.pos hn))]
  exact congrArg (l.a n • ·) ((l.actL n).integral_comp_comm hi)

lemma pull_zero_axis (f : News) (u : ℝ) : l.pull f (tx u 0) = 0 :=
  ite_eq_left (sp_tx ..)

lemma pull_degree (f : News) (p : V 4) : l.pull f p = l.pull f (toCyl p) := by
  by_cases hp : sp p = 0
  · rw [pull, ite_eq_left hp, toCyl, Function.comp_apply, hp, dir_zero, l.pull_zero_axis]
  · rw [pull, ite_eq_right hp, l.pull_eq f (toCyl_mem hp)]

/-- The tensor with conformal weight carried by the new shear. -/
def carry (σ : News) : News := fun p => l.a (sp (toCyl p)) • l.pull σ p

lemma carry_eq (σ : News) (hp : p ∈ cyl) :
    l.carry σ p = l.a (sp p) • l.act (sp p) (σ (l.map p)) := by
  rw [carry, toCyl_eq hp, l.pull_eq _ hp]

lemma carry_tx (σ : News) (hn : n ∈ sky) (t : ℝ) :
    l.carry σ (tx t n) = l.a n • l.actL n (σ (tx (l.b n * t + l.c n) (l.ψ n))) := by
  rw [l.carry_eq σ (tx_mem_cyl.mpr hn), map_tx, sp_tx]; rfl

lemma cd_carry {σ : News} (hf : Angular σ) (hp : p ∈ cyl) :
    ContDiffAt ℝ ∞ (l.carry σ) p :=
  ((l.cd_a (toCyl_mem (cyl_sp_ne hp))).comp p (contDiff_sp.contDiffAt.comp p
    (cd_toCyl (cyl_sp_ne hp)))).smul (l.cd_pull (fun _ h => (hf _ h).cd) hp)

lemma smooth_carry {σ : News} (h : Angular (l.carry σ)) : Smooth (l.carry σ) where
  angular := h
  degree p := by
    change _ = l.carry σ (toCyl p)
    have eq : toCyl (toCyl p) = toCyl p := by simp [toCyl]
    rw [carry, carry, eq, l.pull_degree _ p]
  zero _ := by rw [carry, l.pull_zero_axis, smul_zero]

namespace Admissible
variable {l} (hl : l.Admissible)
include hl

lemma trace_act {A} (hp : p ∈ cyl) (ht : A *ᵥ sp (l.map p) = 0) :
    (l.act (sp p) A).trace = l.b (sp p) ^ 2 • Matrix.trace A := by
  rw [act, Matrix.trace_mul_cycle, hl.right hp, Matrix.trace_mul_comm,
      Matrix.mul_smul, mul_q ht, Matrix.trace_smul]

lemma smooth_pull {f : News} (hf : Smooth f) : Smooth (l.pull f) := by
  refine ⟨fun p hp => ?_, l.pull_degree _, l.pull_zero_axis _⟩
  have h := hf.angular _ (l.mem hp)
  have hc := l.cd_pull (fun _ h => (hf.angular _ h).cd) hp
  constructor
  · exact hc
  · rw [l.pull_eq _ hp]
    exact l.act_symm h.symm _
  · rw [l.pull_eq _ hp, l.act_tangent _ hp]
  · rw [l.pull_eq _ hp, hl.trace_act hp h.tangent, h.trace, smul_zero]

lemma power_pull {f : News} (hf : Smooth f) (hp : p ∈ cyl) :
    Power.power (l.pull f) p = l.b (sp p) ^ 2 * l.b (sp p) ^ 2 * Power.power f (l.map p) := by
  have tr {A : Mat 3 3} (h : A.IsSymm) : Power.sq A = (A * A).trace := by
    have e : Power.sq A = (A * Aᵀ).trace := by
      simp only [Power.sq, pow_two]
      rfl
    rw [e, h]
  have h := hf.angular _ (l.mem hp)
  rw [Power.power, Power.power, l.pull_eq _ hp, tr h.symm, tr (l.act_symm h.symm _)]
  have ha : l.act (sp p) (f (l.map p)) * l.act (sp p) (f (l.map p)) =
      l.b (sp p) ^ 2 • l.act (sp p) (f (l.map p) * f (l.map p)) := by
    unfold act
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (l.J (sp p))ᵀ, hl.right hp,
        Matrix.mul_smul, mul_assoc (l.J (sp p)) _ (q _), mul_q h.tangent, Matrix.smul_mul, Matrix.smul_mul,
        mul_assoc (l.J (sp p)) _ (f (l.map p))]
  rw [ha, Matrix.trace_smul, hl.trace_act hp, smul_smul]
  · rfl
  · rw [← Matrix.mulVec_mulVec, h.tangent, Matrix.mulVec_zero]

lemma inverse {r : Label} (hr : r.Admissible) (h : LeftInvOn r.map l.map cyl)
    {f : News} (hf : Smooth f) : l.pull (r.pull f) = f := by
  refine smooth_ext (hl.smooth_pull (hr.smooth_pull hf)) hf (fun p hp => ?_)
  have ht := hf.angular _ hp
  have t := congrArg Matrix.transpose (mul_q ht.tangent)
  rw [Matrix.transpose_mul, ht.symm, q_transpose] at t
  rw [l.pull_eq _ hp, r.pull_eq _ (l.mem hp), h hp, act, act, ← mul_assoc, ← mul_assoc,
      mul_assoc, ← Matrix.transpose_mul, J_inv h hp, q_transpose, t, mul_q ht.tangent]

end Admissible
end Label

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Radiation.Frames
