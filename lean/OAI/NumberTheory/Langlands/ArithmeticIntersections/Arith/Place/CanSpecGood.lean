module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CanSpecContinuous
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.GoodOfStrips
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Canonical specialization satisfies the ambient conditions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [IsDense R] [Complete R] (v : R.Place)

open Specialization

variable {A B : R.Bundle} {X : A.Cut} {Y : B.Cut} {a b c : ℝ}

private theorem part_strip_rat (hx : A.Rational X) (hab : a ≤ b) :
    (v.canSpec.strip a b A X).part b = (A.shift v b).sat X ⊔ (v.scalarLat A a).part b := by
  rw [strip, part_grow, v.canSpec_rat a b hx, ← v.proj_push_sat a b hx,
    Mor.pull_push, ker_proj_part, min_eq_left hab]

private theorem sup_rat (hx : A.Rational X) (hab : a ≤ b) (hbc : b ≤ c) :
    v.canSpec.strip a c A X ⊔ v.scalarLat A b = v.canSpec.strip b c A X := by
  have ha := v.canSpec.strip_upper a c A X
  have hb : v.scalarLat A b ≤ v.scalarLat A c := Lat.scalar_mono hbc
  have hs := Lat.scalar_mono hab (A := A) (v := v)
  rw [← Lat.part_inj (sup_le ha hb) (v.canSpec.strip_upper _ _ _ _),
    Lat.part_sup ha hb, v.part_strip_rat hx (hab.trans hbc), v.part_strip_rat hx hbc,
    sup_assoc, sup_eq_right.mpr ((Lat.part_le_part (hs.trans hb) hb).mpr hs)]

private theorem inf_rat (hx : A.Rational X) (hab : a ≤ b) (hbc : b ≤ c) :
    v.canSpec.strip a c A X ⊓ v.scalarLat A b = v.canSpec.strip a b A X := by
  have ha := v.canSpec.strip_upper a c A X
  have hb : v.scalarLat A b ≤ v.scalarLat A c := Lat.scalar_mono hbc
  have hl := v.canSpec.strip_upper a b A X
  have hs := Lat.scalar_mono hab (A := A) (v := v)
  have e := (hx.shift v c).sat_pull (A.shift v b) (v.trans b c A.obj)
  rw [v.map_trans hbc, Mor.aid_pull] at e
  rw [← Lat.part_inj (inf_le_left.trans ha) (hl.trans hb),
    Lat.part_inf ha hb, v.part_strip_rat hx (hab.trans hbc),
    ← Lat.trans_push_part hbc hl, v.part_strip_rat hx hab,
    Mor.push_sup, Lat.trans_push_part hbc hs, e, Mor.push_pull,
    inf_comm, ← inf_sup_assoc_of_le _ ((Lat.part_le_part (hs.trans hb) hb).mpr hs),
    Lat.part_scalarLat hbc, inf_comm]

private theorem tensor_rat (b d h : ℝ) (hh : 0 ≤ h)
    (hx : A.Rational X) (hy : B.Rational Y) :
    (v.canSpec.strip (b - h) b A X).tensor (v.canSpec.strip (d - h) d B Y) ≤
      v.canSpec.strip (b + d - h) (b + d) (A.tensor B) (X.tensor Y) := by
  have hxy := hx.tensor hy
  have lx := v.canSpec.strip_upper (b - h) b A X
  have ly := v.canSpec.strip_upper (d - h) d B Y
  have tx : v.scalarLat A (b - h) ≤ v.scalarLat A b := Lat.scalar_mono (sub_le_self _ hh)
  have ty : v.scalarLat B (d - h) ≤ v.scalarLat B d := Lat.scalar_mono (sub_le_self _ hh)
  obtain ⟨i, hi⟩ := Lat.shift_tensor_integral v b d A B
  rw [← Lat.part_le_part (Lat.tensor_upper lx ly) (v.canSpec.strip_upper _ _ _ _),
    Lat.part_tensor lx ly i hi, v.part_strip_rat hx (sub_le_self _ hh),
    v.part_strip_rat hy (sub_le_self _ hh), v.part_strip_rat hxy (sub_le_self _ hh),
    Sb.sup_tensor, Sb.tensor_sup, Mor.push_sup, Mor.push_sup]
  refine sup_le (sup_le (le_sup_of_le_left ?_) (le_sup_of_le_right ?_)) (le_sup_of_le_right ?_)
  · rw [(hxy.shift v _).le_sat_iff,
      Bundle.fiber_push ((A.shift v b).tensor (B.shift v d)), hi, Mor.aid_push,
      Bundle.fiber_tensor, (hx.shift v _).fiber_sat, (hy.shift v _).fiber_sat]
  · have t := Lat.part_tensor (le_refl (v.scalarLat A b)) ty i hi
    rw [Lat.scalar_tensor, Lat.part_scalarLat_self, ← add_sub_assoc] at t
    rw [t]
    exact i.push_mono (Sb.tensor_mono le_top le_rfl)
  · have t := Lat.part_tensor tx (le_refl (v.scalarLat B d)) i hi
    rw [Lat.scalar_tensor, Lat.part_scalarLat_self, sub_add_eq_add_sub] at t
    rw [t]
    exact i.push_mono (Sb.tensor_mono le_rfl le_top)

-- Use the L¹ metric here only (do not export the instance).
@[instance_reducible] private def latMetric {R : Arith} {v : R.Place} {A : R.Bundle} :
    MetricSpace (v.Lat A) := Ranked.metricSpace _

attribute [local instance] latMetric

open scoped RankMetric

private theorem cont_strip (a b : ℝ) (A : R.Bundle) : Continuous (v.canSpec.strip a b A) := by
  have g : LipschitzWith ⟨v.weight⁻¹, inv_nonneg_of_nonneg v.weight_pos.le⟩ (v.grow a b A) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_rdist, dist_eq_rdist, rdist_grow, div_eq_inv_mul]; exact le_rfl
  exact g.continuous.comp (v.continuous_canSpec a b A)

theorem canSpec_good : v.canSpec.Good := by
  refine good_of_strips _ (fun a b => v.len_canSpec a b) (fun a b => v.push_canSpec a b) ?_ ?_ ?_
  · intro a b c hab hbc A X
    induction X using A.rational_induction with
    | h =>
      exact isClosed_eq ((v.cont_strip ..).inf continuous_const) (v.cont_strip ..)
    | k X hx => exact v.inf_rat hx hab hbc
  · intro a b c hab hbc A X
    induction X using A.rational_induction with
    | h =>
      exact isClosed_eq ((v.cont_strip ..).sup continuous_const) (v.cont_strip ..)
    | k X hx => exact v.sup_rat hx hab hbc
  · intro b d h hh A B X Y
    induction X using A.rational_induction with
    | h =>
      have c : Continuous (fun X : A.Cut => X.tensor Y) :=
        continuous_of_mono_rank (fun _ _ k => Sb.tensor_mono k le_rfl) (Ranked.rk Y)
          fun X X' _ => by rw [Sb.rk_tensor, Sb.rk_tensor, ← sub_mul, mul_comm]
      have t (y : v.Lat B) : Continuous (fun x : v.Lat A => x.tensor y) :=
        continuous_of_mono_rank (fun _ _ k => Lat.tensor_mono k le_rfl) B.rank
          fun x x' _ => by
            rw [Lat.rank_tensor, Lat.rank_tensor, add_sub_add_left_eq_sub, ← sub_mul, mul_comm]
      exact isClosed_le ((t _).comp (v.cont_strip ..)) ((v.cont_strip ..).comp c)
    | k X hx =>
      induction Y using B.rational_induction with
      | h =>
        have c : Continuous (fun Y : B.Cut => X.tensor Y) :=
          continuous_of_mono_rank (fun _ _ k => Sb.tensor_mono le_rfl k) (Ranked.rk X)
            fun Y Y' _ => by rw [Sb.rk_tensor, Sb.rk_tensor, ← mul_sub]
        have t (x : v.Lat A) : Continuous (fun y : v.Lat B => x.tensor y) :=
          continuous_of_mono_rank (fun _ _ k => Lat.tensor_mono le_rfl k) A.rank
            fun y y' _ => by
              rw [Lat.rank_tensor, Lat.rank_tensor, add_sub_add_right_eq_sub, ← mul_sub]
        exact isClosed_le ((t _).comp (v.cont_strip ..)) ((v.cont_strip ..).comp c)
      | k Y hy => exact v.tensor_rat b d h hh hx hy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
