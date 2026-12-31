module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Canonical specialization by continuity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

section Continuity

theorem continuous_of_mono_rank {L M : Type*} [Lattice L] [Ranked L] [MetricSpace L] [RankMetric L]
    [Lattice M] [Ranked M] [MetricSpace M] [RankMetric M] {f : L → M}
    (h : Monotone f) (c : ℝ)
    (k : ∀ x y, x ≤ y → Ranked.rk (f y) - Ranked.rk (f x) ≤ c * (Ranked.rk y - Ranked.rk x)) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨max c 0, le_max_right ..⟩) fun x y => ?_).continuous
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left c 0) dist_nonneg)
  rw [dist_eq_rdist, rdist_eq, dist_eq_rdist, rdist_eq]
  exact (sub_le_sub (rk_mono (sup_le (h le_sup_left) (h le_sup_right)))
    (rk_mono (le_inf (h inf_le_left) (h inf_le_right)))).trans
      (k _ _ (inf_le_left.trans le_sup_left))

theorem continuous_push_torsion {X Y : R.C} [IsTorsion X] [IsTorsion Y] (f : Mor X Y) :
    Continuous f.push :=
  continuous_of_mono_rank f.push_mono 1 fun _ _ h => by
    simp only [rk_sb, one_mul, R.deg_push]
    have t := rk_mono (inf_le_inf_right f.ker h)
    rw [rk_sb, rk_sb] at t
    linarith

end Continuity

@[elab_as_elim] theorem Bundle.rational_induction [IsDense R] (A : R.Bundle)
    {motive : A.Cut → Prop} (h : IsClosed {X | motive X})
    (k : ∀ X, A.Rational X → motive X) (X : A.Cut) : motive X :=
  closure_minimal (fun _ => k _) h (A.dense X)

namespace Place

variable (v : R.Place) (a b : ℝ) {A B : R.Bundle}

private theorem near_iff (X : A.Cut) (S) :
    v.NearSp a b A X S ↔
      ∀ Y, A.Rational Y →
        dist S (v.spRat a b A Y) ≤ v.weight * width a b * dist X Y := by
  refine forall_congr' fun Y => imp_congr_right fun _ => ?_
  rw [len, len, ← sub_div, div_le_iff₀ v.weight_pos, mul_comm _ v.weight, ← mul_assoc,
    dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq]
  rfl

theorem dist_spRat {X Y : A.Cut} (hx : A.Rational X) (hy : A.Rational Y) :
    dist (v.spRat a b A X) (v.spRat a b A Y) ≤ v.weight * width a b * dist X Y := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, mul_sub]
  have h := hx.sup hy
  have k := hx.inf hy
  have hr {X : A.Cut} (hx : A.Rational X) :
      Ranked.rk (v.spRat a b A X) = v.weight * width a b * Ranked.rk X :=
    v.deg_spRat a b hx
  rw [← hr h, ← hr k]
  exact sub_le_sub
    (rk_mono (sup_le (v.spRat_mono a b hx h le_sup_left) (v.spRat_mono a b hy h le_sup_right)))
    (rk_mono (le_inf (v.spRat_mono a b k hx inf_le_left) (v.spRat_mono a b k hy inf_le_right)))

variable [IsDense R] [Complete R]

private theorem extension :
    ∃ g : A.Cut → Sb (v.reduce a b A.obj), Continuous g ∧
      ∀ X, A.Rational X → g X = v.spRat a b A X := by
  let f : {X | A.Rational X} → Sb (v.reduce a b A.obj) := fun x => v.spRat a b A x
  have h : UniformContinuous f := (LipschitzWith.of_dist_le_mul
    (K := ⟨_, mul_nonneg v.weight_pos.le (show 0 ≤ width a b by exact le_max_right ..)⟩)
    (f := f) fun x y => v.dist_spRat a b x.2 y.2).uniformContinuous
  exact ⟨A.dense.extend f, (A.dense.uniformContinuous_extend h).continuous,
    fun X hx => A.dense.extend_eq h.continuous ⟨X,hx⟩⟩

private theorem canSpec_extension (A : R.Bundle) :
    Continuous (v.canSpec.sp a b A) ∧
      ∀ X, A.Rational X → v.canSpec.sp a b A X = v.spRat a b A X := by
  obtain ⟨g, hc, he⟩ := v.extension a b (A := A)
  have eg : v.canSpec.sp a b A = g := by
    funext X
    have hex : ∃ S, v.NearSp a b A X S := by
      refine ⟨g X, (v.near_iff a b _ _).mpr fun Y hy => ?_⟩
      induction X using A.rational_induction with
      | h =>
        exact isClosed_le (hc.dist continuous_const)
          (continuous_const.mul (continuous_id.dist continuous_const))
      | k X hx => rw [he _ hx]; exact v.dist_spRat a b hx hy
    simp only [canSpec, dite_eq_left hex]
    have h (Y) : dist hex.choose (g Y) ≤ v.weight * width a b * dist X Y := by
      induction Y using A.rational_induction with
      | h =>
        exact isClosed_le (continuous_const.dist hc)
          (continuous_const.mul (continuous_const.dist continuous_id))
      | k Y hy => rw [he _ hy]; exact (v.near_iff a b _ _).mp hex.choose_spec Y hy
    simpa using h X
  rw [eg]
  exact ⟨hc, he⟩

theorem continuous_canSpec (A : R.Bundle) : Continuous (v.canSpec.sp a b A) :=
  (v.canSpec_extension a b A).1

theorem canSpec_rat {X : A.Cut} (hx : A.Rational X) :
    v.canSpec.sp a b A X = v.spRat a b A X :=
  (v.canSpec_extension a b A).2 X hx

theorem len_canSpec (A : R.Bundle) (X : A.Cut) :
    v.len (v.canSpec.sp a b A X).obj = width a b * R.rank X.obj := by
  induction X using A.rational_induction with
  | h =>
    exact isClosed_eq ((continuous_rk.comp (v.continuous_canSpec a b A)).div_const _)
      (continuous_const.mul continuous_rk)
  | k X hx => rw [v.canSpec_rat a b hx, v.len_spRat a b hx]

open scoped RankMetric in
theorem push_canSpec (A B : R.Bundle) {X : A.Cut} {Y : B.Cut}
    (f : Mor A.obj B.obj) (h : (A.map B f).push X ≤ Y) :
    ((v.reduce a b).map f).push (v.canSpec.sp a b A X) ≤ v.canSpec.sp a b B Y := by
  rw [← sup_eq_right.mpr h]
  clear h
  have c := v.continuous_canSpec a b
  induction X using A.rational_induction with
  | h =>
    exact isClosed_le ((continuous_push_torsion _).comp (c A))
      ((c B).comp ((A.map B f).continuous_push.sup continuous_const))
  | k X hx =>
    induction Y using B.rational_induction with
    | h => exact isClosed_le continuous_const ((c B).comp (continuous_const.sup continuous_id))
    | k Y hy =>
      have t := (hx.push B f).sup hy
      rw [v.canSpec_rat a b hx, v.canSpec_rat a b t]
      exact v.push_spRat_le a b hx t f le_sup_left

end Place
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
