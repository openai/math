module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Excess: compact sets of cuts

`excessMap_le`: Lipschitz in cuts with scale width.
`sum_excessMap_compact`: weighted sum for a compact family of cuts is bounded
by a constant plus a small multiple of the total weighted width.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Set

section

variable (R : Arith) {S T : R.C} [IsTorsion S] [IsTorsion T] (f : Mor S T)

theorem gap_gc (X : Sb S) (Y : Sb T) : gap (f.push X) Y = gap X (f.pull Y) := by
  rw [gap_eq, gap, sub_eq_sub_iff_add_eq_add]
  exact R.deg_exchange ..

theorem gap_push (X Y : Sb S) : gap (f.push X) (f.push Y) ≤ gap X Y := by
  rw [R.gap_gc]
  exact gap_anti_right (f.push_le_iff.mp le_rfl) _

theorem gap_pull (X Y : Sb T) : gap (f.pull X) (f.pull Y) ≤ gap X Y := by
  rw [← R.gap_gc]
  exact gap_mono_left (f.push_le_iff.mpr le_rfl) _

end

variable {R : Arith}

private theorem rk_sub {α : Type*} [Lattice α] [Ranked α] (x y u v : α) :
    rk (x ⊓ y) - rk (u ⊓ v) ≤ gap x u + gap y v := by
  apply le_trans (b := gap (x ⊓ y) (u ⊓ v))
  · exact sub_le_sub_left (rk_mono inf_le_right) _
  exact (le_add_of_nonneg_left (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)

namespace Specialization

variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)
  (A B : R.Bundle) (f : Mor A.obj B.obj)

theorem excessMap_le (X X' : A.Cut) (Y Y' : B.Cut) :
    s.excessMap a b A B f X Y ≤
    s.excessMap a b A B f X' Y' + width a b * (dist X X' + dist Y Y') := by
  let lo x y := x ⊓ (A.map B f).pull y
  let hi x y := s.sp a b A x ⊓ ((v.reduce a b).map f).pull (s.sp a b B y)
  have h : rk (lo X' Y') - rk (lo X Y) ≤ gap X' X + gap Y' Y :=
    (rk_sub ..).trans (add_le_add le_rfl (Mor.gap_pull ..))
  have k : rk (hi X Y) / v.weight - rk (hi X' Y') / v.weight ≤
      width a b * (gap X X' + gap Y Y') := by
    rw [← sub_div, div_le_iff₀ v.weight_pos, mul_comm _ v.weight, ← mul_assoc, mul_add]
    exact (rk_sub ..).trans (add_le_add (s.gap_sp_le ..)
      ((R.gap_pull ..).trans (s.gap_sp_le ..)))
  change rk (hi X Y) / v.weight - width a b * rk (lo X Y) ≤
    (rk (hi X' Y') / v.weight - width a b * rk (lo X' Y')) + _
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist]
  linarith only [k,mul_le_mul_of_nonneg_left h (show 0 ≤ width a b from le_max_right ..)]

theorem excess_le (X X' Y Y' : A.Cut) :
    s.excess a b A X Y ≤ s.excess a b A X' Y' + width a b * (dist X X' + dist Y Y') := by
  simpa using s.excessMap_le a b A A (aid _) X X' Y Y'

end Specialization

variable [IsDense R] [Excess R] {A B : R.Bundle} (f : Mor A.obj B.obj)
  {K : Set (A.Cut × B.Cut)} {ε : ℝ}

theorem sum_excessMap_compact (hK : IsCompact K) (he : 0 < ε) :
    ∃ C : ℝ, ∀ {ι : Type*} {v : ι → R.Place},
      Pairwise (fun i j => (v i).Coprime (v j)) →
      ∀ (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
      (t : Finset ι) (a b : ι → ℝ) (x : ι → A.Cut) (y : ι → B.Cut),
      (∀ i ∈ t, (x i,y i) ∈ K) →
      ∑ i ∈ t, (v i).weight *
        ((s i).excessMap (a i) (b i) A B f (x i) (y i) - width (a i) (b i) * ε) ≤ C := by
  let T := {z : A.Cut × B.Cut | A.Rational z.1 ∧ B.Rational z.2}
  have dense : Dense T := A.dense.prod B.dense
  have cover : K ⊆ ⋃ z : T, Metric.ball z.val (ε/2) := fun z _ => by
    obtain ⟨w,wt,d⟩ := dense.exists_dist_lt z (half_pos he)
    exact mem_iUnion.mpr ⟨⟨w,wt⟩,d⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) cover
  refine ⟨∑ z ∈ t, R.deg (A.defect B f z.val.1 z.val.2), ?_⟩
  intro ι v pair s good S a b x y xy
  let e i := (s i).excessMap (a i) (b i) A B f
  apply le_trans (b := ∑ i ∈ S, ∑ z ∈ t, (v i).weight * e i z.val.1 z.val.2)
  · refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨z,hz⟩ := mem_iUnion.mp (ht (xy i hi))
    obtain ⟨zt,d⟩ := mem_iUnion.mp hz
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (v i).weight_pos.le
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (s i).excessMap_nonneg ..) zt)
    rw [sub_le_iff_le_add]
    apply ((s i).excessMap_le ..).trans
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at d
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((add_le_add d.1.le d.2.le).trans_eq (add_halves _))
      (le_max_right ..))
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Excess.deg_defect f z.property.1 z.property.2]
  exact sum_weight_mul_excessMap_le pair s S a b f z.property.1 z.property.2


theorem excessMap_wide (hK : IsCompact K) (he : 0 < ε) :
    ∃ D : ℝ, ∀ {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ),
      D ≤ v.weight * width a b →
      ∀ (x : A.Cut) (y : B.Cut), (x,y) ∈ K →
      s.excessMap a b A B f x y ≤ width a b * ε := by
  obtain ⟨C,h⟩ := sum_excessMap_compact.{0} f hK (half_pos he)
  refine ⟨C / (ε/2), ?_⟩
  intro v s good a b hw x y xy
  specialize h (v := fun _ : Unit => v)
    (fun _ _ ne => (ne (Subsingleton.elim ..)).elim)
    (fun _ => s) {()} (fun _ => a) (fun _ => b) (fun _ => x) (fun _ => y) (fun _ _ => xy)
  rw [Finset.sum_singleton] at h
  replace h := h.trans ((div_le_iff₀ (half_pos he)).mp hw)
  rw [mul_assoc] at h
  linarith only [le_of_mul_le_mul_left h v.weight_pos]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
