module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.Geometry.Langlands.CAT0Products
import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled
import OAI.NumberTheory.Langlands.UltraCAT0
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Sqrt

/-!
# Arrays of squared distances embeddable in a CAT(0) space

For replica solar distance measurements we want to take a positive average
of **squared** distances from possibly different CAT(0) spaces, getting again
a realization in a CAT(0) space. Here we prove a convenient criterion.

* `CATChart.Realizes`: an array `D` has a realization as squared distances
  of points in a complete CAT(0) space.
* `by_tests`: to prove this, it suffices to verify on D all linear
  inequalities in finitely many entries that hold if there is a realization.

Indeed realizable arrays form a closed convex cone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.CATChart

open Geometry.Langlands

open _root_.Filter Set WithLp
open scoped Topology

variable {I : Type}

/-- Display an array as squared distances in a CAT(0) space. -/
structure Witness (D : I × I → ℝ) where
  X : Type
  [metric : MetricSpace X]
  [complete : CompleteSpace X]
  [cat : CAT0 X]
  pt : I → X
  dist_pt (i j) : dist (pt i) (pt j) ^ 2 = D (i,j)

attribute [instance] Witness.metric Witness.complete Witness.cat

def Realizes (D : I × I → ℝ) : Prop :=
  Nonempty (Witness D)

variable {D E : I × I → ℝ}

theorem Realizes.zero : Realizes (0 : I × I → ℝ) := by
  let : CAT0 Unit := ⟨by
    rintro ⟨⟩ ⟨⟩ t _ _
    refine ⟨(), ?_⟩
    rintro ⟨⟩; simp⟩
  exact ⟨⟨Unit, fun _ => (), by simp⟩⟩

theorem Realizes.add (h : Realizes D) (g : Realizes E) : Realizes (D + E) := by
  obtain ⟨W⟩ := h
  obtain ⟨V⟩ := g
  refine ⟨⟨WithLp 2 (W.X × V.X), fun i => toLp 2 (W.pt i, V.pt i), ?_⟩⟩
  intro i j
  rw [dist_sq_toLp, W.dist_pt, V.dist_pt]
  rfl

theorem Realizes.scale (h : Realizes D) {a : ℝ} (ha : 0 ≤ a) : Realizes (a • D) := by
  rcases ha.eq_or_lt with rfl | hp
  · rw [zero_smul]
    apply Realizes.zero
  obtain ⟨W⟩ := h
  let c : PosReal := ⟨Real.sqrt a, Real.sqrt_pos.2 hp⟩
  refine ⟨⟨Rescaled c W.X, fun i => ⟨W.pt i⟩, ?_⟩⟩
  intro i j
  change (Real.sqrt a * dist _ _) ^ 2 = a * D (i,j)
  rw [mul_pow, W.dist_pt, Real.sq_sqrt ha]

private theorem closed [Nonempty I] : IsClosed {D : I × I → ℝ | Realizes D} := by
  refine isClosed_of_closure_subset ?_
  intro D hD
  let S := {D : I × I → ℝ | Realizes D}
  let l := comap (fun x : S => x.val) (𝓝 D)
  have : l.NeBot := mem_closure_iff_comap_neBot.mp hD
  let u := Ultrafilter.of l
  have h : Tendsto (fun x : S => x.val) u (𝓝 D) := map_le_iff_le_comap.mpr (Ultrafilter.of_le l)
  let C (x : S) : Witness x.val := Classical.choice x.property
  let P (i : I) (x : S) := (C x).pt i
  obtain ⟨o⟩ : Nonempty I := inferInstance
  have bd (i : I) : UltraBound u (fun _ => 1) (P o) (P i) := by
    apply UltraBound.of_tendsto
    apply (tendsto_pi_nhds.mp h (i,o)).sqrt.congr
    intro x
    rw [← (C x).dist_pt, Real.sqrt_sq dist_nonneg, NNReal.coe_one, one_mul]
  refine ⟨⟨UltraLimit u (fun _ => 1) (P o), fun i => UltraLimit.mk _ (bd i), ?_⟩⟩
  intro i j
  have hij := (UltraLimit.represents_mk _ (bd i)).tendsto_dist
    (UltraLimit.represents_mk _ (bd j))
  refine tendsto_nhds_unique (hij.pow 2) ((tendsto_pi_nhds.mp h (i,j)).congr fun x => ?_)
  rw [NNReal.coe_one, one_mul]
  exact ((C x).dist_pt ..).symm

private theorem finite_coords (f : (I → ℝ) →L[ℝ] ℝ) :
    ∃ (s : Finset I) (c : I → ℝ), ∀ x, f x = ∑ i ∈ s, c i * x i := by
  classical
  obtain ⟨s,u,w,m⟩ := isOpen_pi_iff.mp (isOpen_Iio.preimage f.continuous)
    0 (show f 0 < 1 by simp)
  have van (x : I → ℝ) (hz : ∀ i ∈ s, x i = 0) : f x = 0 := by
    have a : f ((f x)⁻¹ • x) < 1 := by
      apply m
      intro i hi
      rw [Pi.smul_apply, hz i hi, smul_zero]
      exact (w i hi).2
    by_contra n
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ n] at a
    exact lt_irrefl _ a
  refine ⟨s,fun i => f (Pi.single i 1),fun x => ?_⟩
  have v : f (x - ∑ i ∈ s, x i • Pi.single i (1:ℝ)) = 0 := by
    apply van
    intro j hj
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, ite_eq_left hj, sub_self]
  rw [map_sub, map_sum, sub_eq_zero] at v
  rw [v]; apply Finset.sum_congr rfl
  intros; rw [map_smul, smul_eq_mul, mul_comm]

/-- Test all finitely supported homogeneous linear inequalities valid on
CAT(0)-realizable arrays. -/
theorem by_tests [Nonempty I]
    (h : ∀ (s : Finset (I × I)) (c : I × I → ℝ),
      (∀ E : I × I → ℝ, Realizes E → (∑ i ∈ s, c i * E i) ≤ 0) →
      (∑ i ∈ s, c i * D i) ≤ 0) : Realizes D := by
  by_contra bad
  have v : Convex ℝ {E : I × I → ℝ | Realizes E} := by
    intro _ he _ he' _ _ ha hb _
    exact (Realizes.scale he ha).add (Realizes.scale he' hb)
  obtain ⟨f,u,a,b⟩ := geometric_hahn_banach_closed_point v closed (show D ∉ _ from bad)
  have hu : 0 < u := (map_zero f).symm.trans_lt (a 0 Realizes.zero)
  obtain ⟨s,c,p⟩ := finite_coords f
  suffices f D ≤ 0 from not_lt_of_ge this (hu.trans b)
  rw [p]; apply h
  intro E hE
  rw [← p]
  by_contra! n
  have g := a _ (hE.scale (div_nonneg hu.le n.le))
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ n.ne'] at g
  exact lt_irrefl _ g

end OAI.NumberTheory.Langlands.BlochKato.CATChart
