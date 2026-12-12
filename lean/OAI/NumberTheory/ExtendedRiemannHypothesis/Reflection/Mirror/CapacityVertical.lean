module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
import Mathlib.Analysis.Calculus.Rademacher

/-!
# From upward steps to a vertical bound

We do the calculus part of the controlled vectors geometry. For the squared
distance to an outer point, it suffices that at each upper-half-plane point there's
a symmetric pair of tilted horizontal steps on which the average doesn't decrease.
Differentiating forces upward derivative nonnegative, hence quantitative gain a
unit above by CAT(0).
-/

noncomputable section

open MeasureTheory Filter
open OAI.NumberTheory.Transcendence Tensor Schanuel
open scoped Topology unitInterval

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

/-- There are upward directions with no drop on average at `a`. -/
@[expose] public def UpSteps (g : Plane → ℝ) (a : Plane) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    g a + g a ≤ g (a + δ • !₂[1, ε]) + g (a + δ • !₂[-1, ε])

lemma derivative_nonneg {g : Plane → ℝ} {a : Plane} {D : Plane →L[ℝ] ℝ}
    (h : UpSteps g a) (hd : HasFDerivAt g D a) : 0 ≤ D tip := by
  obtain ⟨ε, hε, H⟩ := h
  have sum : 0 ≤ D !₂[1, ε] + D !₂[-1, ε] := by
    have t := fun z => (hd.hasLineDerivAt z).tendsto_slope_zero_right
    apply ge_of_tendsto ((t _).add (t _))
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [← smul_add]
    exact smul_nonneg (inv_nonneg.mpr (le_of_lt hδ)) (by linarith [H δ hδ])
  have he : !₂[1, ε] + !₂[-1, ε] = (ε + ε) • tip := by
    ext i; fin_cases i <;> simp
  rw [← map_add, he, map_smul, smul_eq_mul] at sum
  exact nonneg_of_mul_nonneg_right sum (by positivity)

variable {X : Type} [MetricSpace X] [CAT.Space X] {f : Plane → X}

lemma sq_shift (hf : Isometry f) (o : X) (a : Plane) (t : I) :
    dist o (f (a + (t : ℝ) • tip)) ^ 2 ≤
      (1 - (t : ℝ)) * dist o (f a) ^ 2 + t * dist o (f (a + tip)) ^ 2 - (1 - (t : ℝ)) * t := by
  have d : dist (f a) (f (a + tip)) = 1 := by
    rw [hf.dist_eq, dist_self_add_right, norm_tip]
  have e : f (a + (t : ℝ) • tip) = CAT.chord (f a) (f (a + tip)) t := by
    apply CAT.eq_chord
    · rw [d, hf.dist_eq, dist_self_add_left, norm_smul, norm_tip, Real.norm_eq_abs,
        abs_of_nonneg t.2.1]
    · rw [d, hf.dist_eq, dist_add_left, dist_comm, dist_eq_norm,
        show tip - (t : ℝ) • tip = (1 - (t : ℝ)) • tip by rw [sub_smul, one_smul],
        norm_smul, norm_tip, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  rw [e]
  simpa only [d, one_pow, mul_one] using CAT.cn (f a) (f (a + tip)) t o

lemma shift_ge_one (hf : Isometry f) (o : X) (a : Plane)
    (h : UpSteps (fun z => dist o (f z) ^ 2) a)
    (hd : DifferentiableAt ℝ (fun z => dist o (f z)) a) :
    1 ≤ dist o (f (a + tip)) := by
  let g (z) := dist o (f z) ^ 2
  let D := fderiv ℝ g a
  have hd' : HasFDerivAt g D a := (hd.pow 2).hasFDerivAt
  have hder : D tip + g a + (1 - 0) ≤ g (a + tip) := by
    apply le_of_tendsto ((((hd'.hasLineDerivAt tip).tendsto_slope_zero_right).add_const _).add
      (tendsto_const_nhds.sub nhdsWithin_le_nhds))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [smul_eq_mul, ← le_sub_iff_add_le, ← le_sub_iff_add_le, inv_mul_le_iff₀ ht.1]
    dsimp only [g]
    linear_combination sq_shift hf o a ⟨t, ht.1.le, ht.2⟩
  apply le_of_sq_le_sq _ dist_nonneg
  change 1 ^ 2 ≤ g (a + tip)
  linarith [derivative_nonneg h hd', show 0 ≤ g a from sq_nonneg _]

public lemma vertical (hf : Isometry f) (o : X)
    (h : ∀ a : Plane, 0 < a 1 → UpSteps (fun z => dist o (f z) ^ 2) a) :
    1 ≤ dist o (f tip) := by
  let U := {a : Plane | 0 < a 1}
  let E := {a | DifferentiableAt ℝ (fun z => dist o (f z)) a}
  let F := {a | 1 ≤ dist o (f (a + tip))}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hE : Dense E :=
    Measure.dense_of_ae (μ := volume)
      ((LipschitzWith.dist_right o).comp hf.lipschitzWith).ae_differentiableAt
  have hF : IsClosed F :=
    isClosed_le continuous_const (continuous_const.dist
      (hf.continuous.comp (continuous_id.add continuous_const)))
  have sub : closure (U ∩ E) ⊆ F :=
    closure_minimal (fun a ha => shift_ge_one hf o a (h a ha.1) ha.2) hF
  have h0 : (0 : Plane) ∈ F := by
    rw [← zero_smul ℝ tip]
    refine hF.mem_of_tendsto (show Tendsto (fun t : ℝ => t • tip) (𝓝[>] 0) _
      from Continuous.continuousWithinAt (by fun_prop)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub (hU.inter_closure ⟨by simpa [U] using (show 0 < t from ht), hE _⟩)
  simpa [F] using h0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
