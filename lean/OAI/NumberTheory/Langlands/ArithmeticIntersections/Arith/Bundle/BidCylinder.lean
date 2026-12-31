module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Bid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Broadcasting a winning bid

Under tensoring on the left by a bundle concentrated about slope `w`,
the HN cut maximizing at the original width gives a near-optimal bid
at width shifted down by `w`, on exactly the cylinder cut.

The version `cylinder_range` allows embedding the target into a larger
bundle where the cuts and charges are specified.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (A B C : R.Bundle)

theorem gap_cylinder (X Y : B.Cut) :
    gap ((tLeft A.gen).sub X) ((tLeft A.gen).sub Y) = A.rank * gap X Y := by
  have h (U : B.Cut) : rk ((tLeft A.gen).sub U) = A.rank * rk U :=
    (tLeft_scales A.gen).sb_mul U
  rw [gap, gap, ← (tLeft_exact _).sub_inf, h, h, ← mul_sub]

theorem dist_cylinder (X Y : B.Cut) :
    dist ((tLeft A.gen).sub X) ((tLeft A.gen).sub Y) = A.rank * dist X Y := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist, gap_cylinder A B, gap_cylinder A B, mul_add]

theorem charge_cylinder (J : CutTilt B.Cut) (X : B.Cut) :
    (J.refMap (tLeft A.gen).sub).charge ((tLeft A.gen).sub X) = A.rank * J.charge X := by
  induction J with
  | nil => simp
  | cons p J ih =>
    simp only [CutTilt.refMap_cons, CutTilt.charge_cons, ih]
    rw [gap_cylinder A B]
    ring

theorem cylinder_pull (J : CutTilt B.Cut) (i : Mor C.gen B.gen) :
    (J.refMap i.pull).refMap (tLeft A.gen).sub =
      (J.refMap (tLeft A.gen).sub).refMap ((tLeft A.gen).map i).pull := by
  rw [← CutTilt.refMap_comp, ← CutTilt.refMap_comp]
  exact congrArg J.refMap (funext ((tLeft_exact _).sub_pull i))

theorem fiber_cylinder (U : Sb B.obj) :
    (A.tensor B).fiber ((tLeft A.obj).sub U) = (tLeft A.gen).sub (B.fiber U) := by
  rw [← Sb.top_tensor, fiber_tensor, fiber_top, Sb.top_tensor]

theorem map_cylinder (i : Mor C.obj B.obj) :
    (A.tensor C).map (A.tensor B) ((tLeft A.obj).map i) = (tLeft A.gen).map (C.map B i) := by
  change (A.tensor C).map (A.tensor B) (aid _ ⊗ₐ i) = _
  rw [map_tensor, A.map_aid]
  rfl

theorem bid_cylinder (J : CutTilt B.Cut) (r v : ℝ) (U : Sb B.obj) :
    (A.tensor B).bid (J.refMap (tLeft A.gen).sub) (r+v) ((tLeft A.obj).sub U) =
    A.rank * B.bid J v U + R.chi r A.obj * R.rk U.obj := by
  have h : R.chi (r+v) ((tLeft A.obj).sub U).obj =
      R.chi (r+v) (A.obj ⊗ₒ U.obj) :=
    R.chi_range_of_monic _ ((R.exact_left A.obj).map_monic U.incl_monic)
  rw [bid, bid, fiber_cylinder, charge_cylinder, h, R.chi_tensor, rank_eq_rk]
  ring

variable [ChargeTensorAPI] [DeviationAPI] [R.Ambient]

theorem charged_bound (J : CutTilt B.Cut) (w r : ℝ) :
    (((A.tensor B).degree + (J.refMap (tLeft A.gen).sub).charges).capacity ⊤ r) ≤
      A.rank * (B.degree + J.charges).capacity ⊤ (r+w) + A.dAbs w * B.rank := by
  have h := ((A.tensorLaw_right B).charges J).concentration ⊤ r w
  rw [Sb.rk_top, Sb.rk_top, AF.sub_top] at h
  rw [A.dAbs_integral, add_comm (_ * _), ← sub_le_iff_le_add]
  exact (abs_le.mp h).2

theorem exists_cylinder (J : CutTilt B.Cut) (w v : ℝ) :
    ∃ V, (A.tensor B).NearBest (J.refMap (tLeft A.gen).sub) (v-w) ⊤ V
        (2 * (A.dAbs w * B.rank)) ∧
      (A.tensor B).fiber V = (tLeft A.gen).sub ((B.degree + J.charges).hn.ge (-v)) := by
  obtain ⟨U, hu, _, hu'⟩ := B.exists_bid J v ⊤
  refine ⟨(tLeft A.obj).sub U, ⟨le_top, fun Y _ => ?_⟩, ?_⟩
  · apply ((A.tensor B).bid_le_capacity _ _ _ le_top).trans
    apply (A.charged_bound B J w _).trans
    rw [sub_add_cancel, show v - w = -w + v by ring, bid_cylinder, hu']

    have h : -A.dAbs w ≤ R.chi (-w) A.obj := by
      rw [chi, neg_mul, ← sub_eq_add_neg, ← A.rank_eq_rk]
      exact (abs_le.mp (A.abs_le_dAbs w)).1
    have hr : R.rk U.obj ≤ B.rank := B.rank_eq_rk.symm ▸ R.rk_le U
    linarith only [mul_le_mul_of_nonneg_right h (R.rk_nonneg U.obj),
      mul_le_mul_of_nonneg_left hr (A.dAbs_nonneg w)]
  · rw [fiber_cylinder, hu, Degree.topOpt_univ]

theorem cylinder_range (J : CutTilt B.Cut) (w v : ℝ) {i : Mor C.obj B.obj} (hi : i.Monic) :
    ∃ V, (A.tensor B).NearBest (J.refMap (tLeft A.gen).sub) (v-w)
        ((tLeft A.obj).sub i.range) V (2 * (A.dAbs w * C.rank)) ∧
      (A.tensor B).fiber V = (tLeft A.gen).sub ((C.map B i).push
        ((C.degree + (J.refMap (C.map B i).pull).charges).hn.ge (-v))) := by
  obtain ⟨U, h, hu⟩ := A.exists_cylinder C (J.refMap (C.map B i).pull) w v
  rw [A.cylinder_pull B C, ← A.map_cylinder] at h
  rw [(R.exact_left A.obj).sub_range]
  exact ⟨_, nearBest_mono_push _ ((R.exact_left A.obj).map_monic hi) h,
    by rw [(A.tensor C).fiber_push, hu, A.map_cylinder, (tLeft_exact _).sub_push]⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
