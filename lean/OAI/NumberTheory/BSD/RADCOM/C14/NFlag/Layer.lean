module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Geometry

/-!
# Normalized flags: layer integrals

Layer formulas below usually use raw lengths; multiply mean or pairing or
distance by the host rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
  {U : C.Cut} {x y : C.NFlag} {a b : ℝ}

theorem Simple.integrableOn (hx : x.Simple) (f : C.Cut → ℝ) :
    IntegrableOn (fun t => f (x.cut t)) (Set.Ioc a b) := by
  flag_at x.host at hx ⊢
  exact hx.integrableOn (fun U : NC x.host => f U.val)

theorem Simple.integrable (hx : x.Simple) (h : x.host = X) (f : C.Cut → ℝ)
    (hb : f ⊥ = 0) (ht : f X.full = 0) :
    Integrable (fun t => f (x.cut t)) := by
  flag_at X at hx ⊢
  exact hx.integrable (f := fun U : NC X => f U.val) hb ht

theorem integrable_dist (h : x.host = y.host) :
    Integrable (fun t => dist (x.cut t) (y.cut t)) := by
  flag_at x.host
  simp_rw [NC.dist_val_mul]
  exact (integrable_dist_cut _ _).const_mul _

theorem integral_dist (hx : x.host = X) (hy : y.host = X) :
    (∫ t, dist (x.cut t) (y.cut t)) = X.rk * x.d₁ y := by
  flag_at X
  simp_rw [NC.dist_val_mul]
  rw [integral_const_mul, integral_dist_cut]

theorem pair_layer_diff (hx : x.host = X) (hy : y.host = X) (hu : U ≤ X.full) :
    Integrable (fun t => len (x.cut t ⊓ U) - len (y.cut t ⊓ U)) ∧
    (∫ t, len (x.cut t ⊓ U) - len (y.cut t ⊓ U)) =
      X.rk * (x.pair (X.indic U) - y.pair (X.indic U)) := by
  let g := OAI.NumberTheory.ShaFiniteness.indic (X.nc U)
  let l := layer (fun V => OAI.NumberTheory.HeckeWeil.AR.pair (ind V) g)
  have step (t : ℝ) :
      len (x.cut t ⊓ U) - len (y.cut t ⊓ U) =
        X.rk * (l (x.valAt X) t - l (y.valAt X) t) := by
    dsimp only [l, layer, g, indic]
    rw [sub_sub_sub_cancel_right, pair_ind, pair_ind, mul_sub]
    flag_at X
    rw [← NC.len_val_mul, ← NC.len_val_mul, NC.val_inf, NC.val_inf, val_nc hu]
  simp_rw [step]
  exact ⟨((integrable_layer_pair ..).sub (integrable_layer_pair ..)).const_mul _, by
    rw [integral_const_mul, integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..),
      integral_layer_pair, integral_layer_pair]
    flag_at X; rfl⟩

theorem pair_layer (h : x.host = X) (hx : x.InCap a b) (hu : U ≤ X.full) :
    X.rk * x.pair (X.indic U) =
      a * len U + ∫ t in Set.Ioc a b, len (x.cut t ⊓ U) := by
  have he := (pair_layer_diff h (host_anchor X a) hu).2
  have step (t : ℝ) :
      len (x.cut t ⊓ U) - len ((X.anchor a).cut t ⊓ U) =
      (Set.Ioc a b).indicator (fun s => len (x.cut s ⊓ U)) t := by
    rw [cut_anchor]
    rcases le_or_gt t a with ha | ha
    · rw [hx.cut_top ha, h, ite_eq_left ha, sub_self,
        Set.indicator_of_notMem (fun hm => ha.not_gt hm.1)]
    rw [ite_eq_right ha.not_ge, bot_inf_eq, Cut.len_bot, sub_zero]
    rcases le_or_gt t b with hb | hb
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc a b from ⟨ha,hb⟩)]
    rw [Set.indicator_of_notMem (fun hm => hb.not_ge hm.2),
      hx.cut_bot hb, bot_inf_eq, Cut.len_bot]
  simp_rw [step] at he
  rw [integral_indicator measurableSet_Ioc, mul_sub] at he
  rw [he]
  have hac : X.rk * (X.anchor a).pair (X.indic U) = a * len U := by
    flag_at X
    rw [pair_anchor_left, indic, CutTheory.len_ind, mul_left_comm,
      ← NC.len_val_mul, val_nc hu]
  rw [hac, add_sub_cancel]

theorem indic_full (X : C.Ob) : X.indic X.full = X.anchor 1 := by
  apply ext (by wt)
  intro t
  rw [cut_indic le_rfl, cut_anchor]
  split_ifs <;> first | rfl | linarith

theorem pair_full (h : x.host = X) : x.pair (X.indic X.full) = x.mean := by
  rw [indic_full]; flag_at X
  rw [pair_anchor, one_mul]

theorem mean_layer (h : x.host = X) (hx : x.InCap a b) :
    X.rk * x.mean = a * X.rk + ∫ t in Set.Ioc a b, len (x.cut t) := by
  rw [← pair_full h, pair_layer h hx le_rfl]
  simp_rw [show ∀ t, x.cut t ⊓ X.full = x.cut t from fun _ => inf_of_le_left (by wt)]
  rfl

theorem integrableOn_len (x : C.NFlag) :
    IntegrableOn (fun t => len (x.cut t)) (Set.Ioc a b) :=
  (Antitone.intervalIntegrable (fun _ _ h => len_mono (x.anti h))).1

theorem integrableOn_inf (x : C.NFlag) (U : C.Cut) :
    IntegrableOn (fun t => len (x.cut t ⊓ U)) (Set.Ioc a b) :=
  (Antitone.intervalIntegrable (fun _ _ h => len_mono (inf_le_inf (x.anti h) le_rfl))).1

theorem d₁_layer (hx : x.host = X) (hy : y.host = X)
    (hx' : x.InCap a b) (hy' : y.InCap a b) :
    X.rk * x.d₁ y = ∫ t in Set.Ioc a b, dist (x.cut t) (y.cut t) := by
  rw [← integral_dist hx hy, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext t
  rcases le_or_gt t a with ha | ha
  · rw [Set.indicator_of_notMem (fun hm => ha.not_gt hm.1),
      hx'.cut_top ha, hy'.cut_top ha, hx, hy, dist_self]
  rcases le_or_gt t b with hb | hb
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioc a b from ⟨ha,hb⟩)]
  rw [Set.indicator_of_notMem (fun hm => hb.not_ge hm.2),
    hx'.cut_bot hb, hy'.cut_bot hb, dist_self]

theorem mean_lipschitz (h : x.host = y.host) : |x.mean - y.mean| ≤ x.d₁ y := by
  flag_at x.host; exact abs_sub_le_d1 ..

theorem pair_lipschitz (hx : x.host = X) (hy : y.host = X) (h : 0 < X.rk)
    (hu : U ≤ X.full) :
    |x.pair (X.indic U) - y.pair (X.indic U)| ≤ x.d₁ y := by
  apply le_of_mul_le_mul_left _ h
  rw [← integral_dist hx hy, ← abs_of_pos h, ← abs_mul,
    ← (pair_layer_diff hx hy hu).2]
  refine (abs_integral_le_integral_abs.trans (integral_mono
    (pair_layer_diff hx hy hu).1.abs (integrable_dist (by wt)) fun t => ?_))
  exact (abs_sub_le_d1 ..).trans (d1_inf_right_le ..)

end OAI.NumberTheory.BSD.RADCOM.Sheet.NFlag
