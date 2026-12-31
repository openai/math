module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Thick

/-!
# Integrating a gated capacity loss

An exit inequality on tensors with a fixed thick prefix gives a lower bound
on the loss, via summing capacity increments. Use fixed step e and spend one
step in the bound; this avoids derivative and integral arguments.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter _root_.Topology
open scoped Ac


variable {R : Arith} [Ambient R]
  {G : Type} (z : TimeGroup G)

abbrev lead (A : R.Bundle) (X : A.Cut) (v : ℝ) :=
  crest A X (scale z * v)

lemma lead_bound (A : R.Bundle) (X : A.Cut) (v e : ℝ) :
    cap z A X v - cap z A X (v-e) ≤ e * rk (lead z A X v) := by
  rw [cap, cap, ← sub_div, div_le_iff₀' (scale_pos _)]
  refine (crest_bound ..).trans ?_
  rw [← mul_sub, sub_sub_cancel, mul_assoc]

/-- Cost on cutting X with D. -/
def lost (A : R.Bundle) (X D : A.Cut) (v : ℝ) :=
  cap z A X v - cap z A (X ⊓ D) v

variable {A : R.Bundle}

lemma lost_nn (X D : A.Cut) (v : ℝ) : 0 ≤ lost z A X D v :=
  sub_nonneg.mpr (cap_mono _ _ inf_le_left _)

lemma lost_rate {V X : A.Cut} (hv : V ≤ X) {v : ℝ} (h : Thick A V (scale z * v))
    (D : A.Cut) {e : ℝ} (he : 0 < e) :
    e * gap V D ≤ lost z A X D (v+e) - lost z A X D v := by
  simp only [lost, cap, ← sub_div, le_div_iff₀' (scale_pos z)]
  have hw : scale z * v ≤ scale z * (v+e) := by
    gcongr
    · exact (scale_pos _).le
    · exact le_add_of_nonneg_right he.le
  have H := h.rate hv D hw
  rwa [← mul_sub, add_sub_cancel_left, mul_assoc] at H

private lemma forward (f g : ℝ → ℝ) {e : ℝ} (he : 0 < e)
    (step : ∀ v, f v - f (v-e) ≤ g v - g (v-e))
    (start : ∀ v, v ≤ 0 → f v ≤ g v) (v : ℝ) :
    f v ≤ g v := by
  obtain ⟨n,h⟩ := exists_nat_gt (v/e)
  rw [div_lt_iff₀ he] at h
  induction n generalizing v with
  | zero => exact start v (by simpa using h.le)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_lt_iff_lt_add] at h
    linarith only [step v, ih (v-e) h]

variable [ChargeTensorAPI] {B : R.Bundle}

lemma gate (ha : A.Neutral)
    (X : A.Cut) {C Y : B.Cut} (hc : C ≤ Y) {d : ℝ} (h : Thick B C (scale z * d))
    (D : (A.tensor B).Cut) {N : ℝ} (hN : 0 ≤ N)
    (test : ∀ V : A.Cut, rk (V.tensor C) ≤ N * gap (V.tensor C) D)
    (v : ℝ) {e : ℝ} (he : 0 < e) :
    rk C * cap z A X v ≤
      N * lost z (A.tensor B) (X.tensor Y) D (v+d+e) := by
  refine forward (fun w => rk C * cap z A X w)
    (fun w => N * lost z (A.tensor B) (X.tensor Y) D (w+d+e)) he ?_ ?_ v
  · intro w
    let V := lead z A X w
    have hv : Thick (A.tensor B) (V.tensor C) (scale z * (w+d)) := by
      rw [mul_add]
      exact (thick_crest ..).tensor h
    rw [← mul_sub, ← mul_sub, show w-e+d+e = w+d by ring]
    calc
      _ ≤ rk C * (e * rk V) := mul_le_mul_of_nonneg_left (lead_bound ..) (rk_nonneg _)
      _ = e * rk (V.tensor C) := by rw [Sb.rk_tensor]; ring
      _ ≤ e * (N * gap (V.tensor C) D) := mul_le_mul_of_nonneg_left (test V) he.le
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (lost_rate z (Sb.tensor_mono (crest_le ..) hc) hv D he) hN
  · intro w hw
    rw [cap_zero _ ha _ hw, mul_zero]
    exact mul_nonneg hN (lost_nn ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
