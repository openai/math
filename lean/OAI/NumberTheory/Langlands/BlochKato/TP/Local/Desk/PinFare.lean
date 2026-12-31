module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Slack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Price

/-! # Embedding global price pins as fees -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

/-- Formal arch plus finite-positive principal charge. -/
def debt (a : K) : Pin := (-Pin.log a)⁺

theorem debt_nonneg (a) : 0 ≤ debt a := posPart_nonneg _

@[simp] theorem debt_one : debt 1 = 0 := by simp [debt]

@[simp] theorem debt_neg (a) : debt (-a) = debt a := by
  have h : Pin.log (-a) = Pin.log a := Voice.ext fun _ => by simp
  simp [debt,h]

theorem debt_apply (a) (x : PinPoint) : debt a x = max (-Real.log (x.abv a)) 0 :=
  rfl

variable (D : Desk)

/-- Token fee interpreted as a pole payment. -/
def fare (i : ℕ) : Pin →ₗ[ℝ] D.U := (poi i).comp D.pin

theorem fare_mono (i) : Monotone (D.fare i) :=
  fun _ _ h => poi_le_poi.mpr (D.pin_mono h)

theorem fare_nonneg (i) {P} (h : 0 ≤ P) : 0 ≤ D.fare i P :=
  (map_zero _).ge.trans (D.fare_mono i h)

@[simp] theorem fare_H (i) : D.fare i Pin.H = D.H i := rfl

@[simp] theorem fare_inf (i) (P Q) :
    D.fare i (P ⊓ Q) = D.fare i P ⊓ D.fare i Q := by simp [fare,D.pin_inf]

@[simp] theorem hi_fare (x i P) : D.hi x (D.fare i P) = 0 := rfl
@[simp] theorem lo_fare (x i P) : D.lo x (D.fare i P) = 0 := rfl

theorem fare_debt (i a) : -(poi i (D.pin (Pin.log a))) ≤ D.fare i (debt a) :=
  (map_neg (D.fare i) _).ge.trans (D.fare_mono i (le_posPart _))

/-- Pair CRT charge. -/
def bond (a b : Intpt) : ℝ := 4 * (seedFee a + seedFee b + 1)
def pairFare (a b : Intpt) : Pin :=
  bond a b • Pin.H + debt ((b:K) - (a:K))

theorem bond_nonneg (a b) : 0 ≤ bond a b :=
  mul_nonneg (by norm_num) (add_nonneg (add_nonneg (seedFee_nonneg _) (seedFee_nonneg _))
    zero_le_one)

theorem pairFare_nonneg (a b) : 0 ≤ pairFare a b :=
  add_nonneg (smul_nonneg (bond_nonneg ..) Pin.H_nonneg) (debt_nonneg _)

theorem pairFare_comm (a b) : pairFare a b = pairFare b a := by
  rw [pairFare,pairFare,bond,bond,add_comm (seedFee a),← debt_neg,neg_sub]

@[simp] theorem pairFare_one_zero : pairFare 1 0 = (20:ℝ) • Pin.H := by
  rw [pairFare,bond,seedFee_zero,seedFee_one,
    show (4:ℝ)*(2+2+1) = 20 by norm_num]
  simp


private def charge (x : Q) (r : ℝ) := D.top x + r • D.H x.1

private theorem charge_mono (x) : Monotone (D.charge x) :=
  fun _ _ h => add_le_add le_rfl (smul_le_smul_of_nonneg_right h (D.H_nonneg _))

private theorem charge_add (x) (r s) :
    D.charge x r + s • D.H x.1 = D.charge x (r+s) := by
  rw [charge,charge,add_smul r s (D.H x.1),add_assoc]

variable {D} {F : Shape D.B ℝ}
variable (hf : F.Regular)
include hf

theorem tariff_pair {a b : Intpt} (hab : a ≠ b) {x : Q}
    (ha : Tariff F x.1 (stamp x a).f (D.top x + seedFee a • D.H x.1) 1)
    (hb : Tariff F x.1 (stamp x b).f (D.top x + seedFee b • D.H x.1) 1) :
    Tariff F x.1 1 (D.top x + D.fare x.1 (pairFare a b)) 1 ∧
    Tariff F x.1 (X x.2) (D.top x + D.fare x.1 (pairFare a b)) 1 := by
  let v : K := (b:K) - (a:K)
  let z := D.fare x.1 (debt v)
  let w := seedFee a + seedFee b + 1
  have haw : seedFee a + 1 ≤ w := add_le_add
    (le_add_of_nonneg_right (seedFee_nonneg _)) le_rfl
  have hbw : seedFee b + 1 ≤ w := add_le_add
    (le_add_of_nonneg_left (seedFee_nonneg _)) le_rfl
  have hw : 0 ≤ w := add_nonneg (add_nonneg (seedFee_nonneg _) (seedFee_nonneg _)) zero_le_one
  have ha' := ha.mono hf (D.charge_mono x
    (show seedFee a ≤ w by linarith only [haw]))
  have hb' := hb.mono hf (D.charge_mono x
    (show seedFee b ≤ w by linarith only [hbw]))
  have hone : Tariff F x.1 1 (D.charge x (2*w) + z) 1 := by
    have h := ha'.add hf (hb'.neg hf)
    have e : (stamp x a).f + -(stamp x b).f = C v * 1 := by
      simp only [stamp_f,v,map_sub]; ring
    rw [D.charge_add,e] at h
    have hv : IsIntegral ℤ v := IsIntegral.sub b.prop a.prop
    have hne : v ≠ 0 := sub_ne_zero.mpr fun he => hab (Subtype.ext he.symm)
    apply (h.remove hf (integral_C hv) integral_one
      (fun _ => D.T_constant x.1 hv hne)).mono hf
    rw [sub_eq_add_neg]
    refine add_le_add (D.charge_mono x ?_) (D.fare_debt _ _)
    rw [two_mul]
    apply add_le_add le_rfl
    rw [drip,rate_neg,← le_sub_iff_add_le]
    exact max_le ((rate_f ..).trans (le_sub_iff_add_le.mpr haw))
      ((rate_f ..).trans (le_sub_iff_add_le.mpr hbw))
  rw [pairFare,map_add,map_smul,D.fare_H,← add_assoc]
  constructor
  · exact hone.mono hf (add_le_add (D.charge_mono x
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hw)) le_rfl)
  · have hrate : rate (C (a:K) : Film) ≤ seedFee a := rate_z x a
    have hzero : Tariff F x.1 (C (a:K)) (w • D.H x.1) 0 := by
      apply (Tariff.base hf _ (integral_C a.prop)).mono hf
      rw [D.bill_eq,D.dress_C,zero_add]
      exact smul_le_smul_of_nonneg_right (by linarith only [hrate,haw]) (D.H_nonneg _)
    have h := hone.mul hf hzero
    rw [add_zero, one_mul,add_right_comm, D.charge_add] at h
    have hbnd : D.charge x w ≤ D.charge x (2*w+w) + z :=
      (D.charge_mono x (le_add_of_nonneg_left (mul_nonneg (by norm_num) hw))).trans
        (le_add_of_nonneg_right (D.fare_nonneg _ (debt_nonneg _)))
    have h' := (ha'.mono hf hbnd).add hf h
    rw [show (stamp x a).f + C (a:K) = X x.2 by rw [stamp_f,sub_add_cancel],
      add_right_comm,D.charge_add] at h'
    refine h'.mono hf (add_le_add (D.charge_mono x ?_) le_rfl)
    have hu := max_le (rate_f x a) hrate
    change 2*w+w+(max (rate (stamp x a).f) (rate (C (a:K) : Film)) + 1) ≤ 4*w
    linarith only [hu,haw]

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
