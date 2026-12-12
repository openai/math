module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.LabelBounds
import Mathlib.Data.ZMod.Units
import all OAI.NumberTheory.Vojta.Geometry.Jacobian.AmbientBound
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Small lifts of labels

Given a valid point u and a prime ℓ not dividing Z(x), reduce the x
(and the t) entries mod ℓ^(m+1) and lift to representatives of small
size. At this new x', the values N(x')/Z(x') needn't be integers.
This is the reason for the homogenizing entry w: we can lift it to a
multiple of Z(x'), so that w'·N(x')/Z(x') is integral.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open MvPolynomial
open Real (exp log)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

section
variable {R : Type} [CommRing R]

omit [Fintype I] [DecidableEq I] in
private lemma eval_congr {x x' : I → ℤ} (hx : ∀ i, (x i : R) = ↑(x' i))
    (p : MvPolynomial I ℤ) :
    (eval x p : R) = ↑(eval x' p) := by
  simp_rw [← OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient.zEval, hx]

-- On valid points with Z-unit, the residues of x, w and t determine
-- all the residues.
private lemma lab_congr {u v : LabelData I A} (hu : C.Valid u) (hv : C.Valid v)
    (unit : IsUnit (C.z u.x : R))
    (hx : ∀ i, (u.x i : R) = ↑(v.x i)) (hw : (u.w : R) = ↑v.w)
    (ht : ∀ a, (u.t a : R) = ↑(v.t a)) (i : Index I A) :
    (C.label u i : R) = ↑(C.label v i) := by
  cases i with
  | y a i =>
      rw [label, label]
      apply unit.mul_left_cancel
      have hz : (C.z u.x : R) = ↑(C.z v.x) := eval_congr hx _
      rw [← Int.cast_mul, ← hu.2, hz, ← Int.cast_mul, ← hv.2,
        Int.cast_mul, Int.cast_mul, hw, eval_congr hx]
  | _ =>
      simp only [label, twist, retractionFactor, linear, z, clearingFactor, j, jac,
        Int.cast_mul, Int.cast_pow, Int.cast_sum, eval_congr hx, hx, hw, ht]
end

variable {n r : ℝ} {u : LabelData I A}
local notation "s" => (C.m + 1 : ℕ)
local notation "M" => (C.m : ℝ)

/-- Small-label lift, with size dependent on polynomial height parameter r
and on ℓ but not directly on u. -/
public theorem lift (h : C.Bounds n r) (hu : C.Valid u)
    (ℓ : ℕ) (hp : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ C.z u.x) :
    ∃ a, C.Labeled a ∧ (∀ i, (ℓ : ℤ) ^ s ∣ a i - C.label u i) ∧
      ∀ i, |(a i : ℝ)| ≤ exp (M ^ 20 * (log ℓ + r)) := by
  let q := ℓ ^ s
  have : Fact (1 < q) := ⟨one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)⟩
  let R := log ℓ + r
  have hl : 0 ≤ log ℓ := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
  have h' : C.Bounds n R := h.mono (le_add_of_nonneg_left hl)
  have small (a : ZMod q) : ∃ z : ℤ, (z : ZMod q) = a ∧ Short (M ^ 2 * R) z := by
    refine ⟨a.val, by simp, Short.iff_abs.mpr ?_⟩
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (Nat.cast_le.mpr a.val_lt.le).trans ?_
    unfold q R
    rw [Nat.cast_pow]
    calc
      _ = exp (s * log ℓ) := by rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.mpr hp.pos)]
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        scl only [h.n0, h.n_le, h.one, hl]
  have unit : IsUnit (C.z u.x : ZMod q) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr he).pow_left
  obtain ⟨d, hd⟩ := unit.dvd (a := (u.w : ZMod q))
  obtain ⟨c, hc, bc⟩ := small d
  choose x hx bx using fun i => small (u.x i)
  choose t ht bt using fun a => small (u.t a)
  let v : LabelData I A := ⟨x, C.z x * c, fun a i => eval x (C.N a i) * c, t⟩
  have hz : (C.z x : ZMod q) = ↑(C.z u.x) := eval_congr hx _
  have hw : (v.w : ZMod q) = ↑u.w := by rw [hd]; simp only [v, Int.cast_mul, hz, hc]
  have valid : C.Valid v := by
    refine ⟨?_, fun _ _ => mul_left_comm ..⟩
    change C.z x ≠ 0
    intro h0
    exact unit.ne_zero (hz.symm.trans (by rw [h0, Int.cast_zero]))
  refine ⟨C.label v, ⟨_, valid, rfl⟩, ?_, ?_⟩
  · intro i
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact lab_congr valid hu (show IsUnit (C.z x : ZMod q) by rwa [hz]) hx hw ht i
  · have hsize : M ^ 4 * R + M ^ 2 * R ≤ M ^ 12 * R := by
      scl only [h.n0, h.n_le, h'.one]
    have bw : Short (M ^ 12 * R) v.w := ((h'.short_z bx).mul bc).mono hsize
    have hsm : M ^ 2 * R ≤ M ^ 12 * R := by scl only [h.n0, h.n_le, h'.one]
    exact fun i => ((h'.short_label (u := v) bx bw
      (fun a i => ((h'.short_num bx a i).mul bc).mono hsize)
      (fun a => (bt a).mono hsm)).2 i).abs_le

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
