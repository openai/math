module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Stamp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Growth of the unary charge -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

open Filter

private theorem card_C (a : K) : (C a : Film).support.card ≤ 1 := by
  classical
  change ((monomial 0 a : Film).support).card ≤ 1
  rw [support_monomial]
  split <;> simp

private theorem card_X (x : ℕ) : (X x : Film).support.card ≤ 1 := by
  classical
  change (monomial (Finsupp.single x 1) 1 : Film).support.card ≤ 1
  rw [support_monomial]
  split <;> simp

theorem rate_C (a : K) : rate (C a : Film) = h (C a : Film) := by
  simp [rate,Nat.sub_eq_zero_of_le (card_C a)]

theorem rate_X (x : ℕ) : rate (X x : Film) = 0 := by
  simp [rate,Nat.sub_eq_zero_of_le (card_X x),h_X]

theorem rate_neg (f : Film) : rate (-f) = rate f := by simp [rate,h_neg]

theorem rate_add (f g : Film) : rate (f+g) ≤ rate f + rate g + 2 := by
  classical
  have hc : (f+g).support.card - 1 ≤ (f.support.card-1)+(g.support.card-1)+1 := by
    have hc : (f+g).support.card ≤ f.support.card + g.support.card :=
      (Finset.card_le_card support_add).trans (Finset.card_union_le ..)
    omega
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at hc'
  unfold rate
  have hm : max (h f) (h g) ≤ h f + h g :=
    max_le (le_add_of_nonneg_right (h_nonneg _)) (le_add_of_nonneg_left (h_nonneg _))
  linarith [h_add_le f g]

/-- Bound for both terms in a unary expansion. -/
def seedFee (a : Intpt) := h (C (a : K) : Film) + 2

theorem seedFee_nonneg (a) : 0 ≤ seedFee a := add_nonneg (h_nonneg _) (by norm_num)

@[simp] theorem seedFee_zero : seedFee 0 = 2 := by simp [seedFee,h_zero]
@[simp] theorem seedFee_one : seedFee 1 = 2 := by simp [seedFee,h_one]

theorem rate_z (x a) : rate (stamp x a).z ≤ seedFee a := by
  rw [stamp_z,rate_C]; exact le_add_of_nonneg_right (by norm_num)

theorem rate_f (x a) : rate (stamp x a).f ≤ seedFee a := by
  rw [stamp_f,sub_eq_add_neg]
  apply (rate_add ..).trans
  rw [rate_X,rate_neg,rate_C,zero_add]
  exact le_rfl

theorem k_stamp (x a) : (stamp x a).k ≤ seedFee a := max_le (rate_f ..) (rate_z ..)

theorem dust_stamp (D : Desk) (x a) : D.dust (stamp x a) ≤ seedFee a • D.H x.1 := by
  simp [dust,dress_C]
  exact smul_le_smul_of_nonneg_right (k_stamp ..) (D.H_nonneg _)

/-- Uniform (in marker index) arch fee bound. -/
def readFee (a : Intpt) := seedFee a + (seedFee a + 1)

theorem readFee_nonneg (a) : 0 ≤ readFee a :=
  add_nonneg (seedFee_nonneg _) (add_nonneg (seedFee_nonneg _) zero_le_one)

theorem waste_stamp (D : Desk) (x a) : D.waste (stamp x a) ≤ readFee a • D.H x.1 := by
  rw [waste,stamp_n,Nat.cast_one, div_one,readFee,
    add_smul (seedFee a) (seedFee a + 1) (D.H x.1)]
  exact add_le_add (dust_stamp ..)
    (smul_le_smul_of_nonneg_right (add_le_add (k_stamp ..) le_rfl) (D.H_nonneg _))

@[simp] theorem readFee_one : readFee 1 = 5 := by rw [readFee,seedFee_one]; norm_num

private theorem seedFee_add_natCast (a : Intpt) (N : ℕ) :
    seedFee (a+N) ≤ max (h (C (a : K) : Film)) (Real.log N) + 3 := by
  have h := h_add_le (C (a : K) : Film) (N : Film)
  rw [h_natCast] at h
  simp [seedFee]
  linarith

theorem readFee_growth (a : Intpt) :
    ∀ᶠ N : ℕ in atTop, readFee (a+N) ≤ 2 * Real.log N + 7 := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (h (C (a : K) : Film)))] with N hn
  have hb := seedFee_add_natCast a N
  rw [max_eq_right hn] at hb
  unfold readFee
  linarith

open scoped Classical in
/-- Also paying a uniform surcharge (e.g. for packing). -/
def inkRate (K' : ℝ) (a : Intpt) := if a = 0 then 0 else readFee a + K'

@[simp] theorem inkRate_one (K') : inkRate K' 1 = 5 + K' := by simp [inkRate]

theorem readFee_le {a : Intpt} (ha : a ≠ 0) {K'} (hk : 0 ≤ K') :
    readFee a ≤ inkRate K' a := by
  rw [inkRate,ite_eq_right ha]
  exact le_add_of_nonneg_right hk

theorem rates_inkRate {K'} (hk : 0 ≤ K') : PenRates (inkRate K') where
  zero := by simp [inkRate]
  nonneg a := by
    unfold inkRate
    split
    · exact le_rfl
    · exact add_nonneg (readFee_nonneg _) hk
  growth := by
    refine ⟨3,by norm_num,fun a => ?_⟩
    have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [readFee_growth a, ht.eventually (eventually_ge_atTop (7+K'))] with N hn hn'
    change 7 + K' ≤ Real.log N at hn'
    unfold inkRate
    split <;> linarith

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
