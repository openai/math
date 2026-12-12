module

public import OAI.NumberTheory.ABC.Transport.HermiteMain
public import OAI.NumberTheory.ABC.Effective.Fold.IdentityTransport
import OAI.NumberTheory.ABC.Transport.Good

public section

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder
open Hermite Matrix

/-- If a transport matrix reduces invertibly, with blocks indexed by the masks at
the destination, then one can correct to the identity reduction. -/
private theorem correct {M ι : Type} [Mul M] [Fintype ι] [DecidableEq ι]
    {P : PacketSys M} {x y : ι → M} {R : Matrix ι ι ℤ} {h l : ℝ}
    (g : Good P x y R h l) (ℓ : ℕ) [Fact ℓ.Prime]
    (unit : IsUnit (red ℓ R))
    (off : ∀ i j, y i ≠ y j → red ℓ R i j = 0) :
    IdTrip P ℓ x y (h + Real.log (1 + (ℓ : ℝ) * Fintype.card ι)) l := by
  classical
  obtain ⟨A, inv⟩ : ∃ A, A * red ℓ R = 1 := unit.exists_left_inv
  -- Lift same-mask blocks of a left inverse by small entries, zero elsewhere.
  let B : Matrix ι ι ℤ := .of fun i j => if y i = y j then ↑(A i j).val else 0
  have cancel : red ℓ B * red ℓ R = 1 := by
    ext i j
    by_cases same : y i = y j
    · rw [← inv, mul_apply, mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases eq : y i = y k
      · simp [red, B, eq]
      · rw [off k j (fun e => eq (same.trans e.symm)), mul_zero, mul_zero]
    · rw [one_apply_ne (ne_of_apply_ne _ same), mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases eq : y i = y k
      · rw [off k j (fun e => same (eq.trans e)), mul_zero]
      · simp [red, B, eq]
  -- The zero discrepancy matrix gives zero leakage.
  have corr : Good P y y B (Real.log (1 + (ℓ : ℝ) * Fintype.card ι)) 0 := by
    apply Good.mk'
    · have d := congrArg det cancel
      rw [det_mul, det_one] at d
      have map : (red ℓ B).det = (Int.castRingHom (ZMod ℓ)) B.det :=
        ((Int.castRingHom (ZMod ℓ)).map_det B).symm
      intro z
      rw [map, z, map_zero, zero_mul] at d
      exact zero_ne_one d
    · intro i
      rw [Real.exp_log (by positivity)]
      have small (j) : |(B i j : ℝ)| ≤ ℓ := by
        simp only [B, of_apply]
        split
        · rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
          exact_mod_cast (A i j).val_lt.le
        · simp
      refine (Finset.sum_le_sum (fun j _ => small j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      exact le_add_of_nonneg_left zero_le_one
    · apply Filter.Eventually.of_forall
      intro p _ a
      have z : discrepancy ((P p).F ∘ (a * y ·)) ((P p).F ∘ (a * y ·)) (red p B) = 0 := by
        ext ⟨i, v⟩ ⟨j, b⟩
        rw [discrepancy_apply, Matrix.zero_apply]
        by_cases same : y i = y j
        · simp [same]
        · simp [red, B, same]
      unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank
      rw [z]
      simp
  exact IdTrip.mk (by simpa only [add_zero] using g.trans corr)
    (show red ℓ (B * R) = 1 by rw [red_mul, cancel])

/-- Corrected Hermite move. -/
theorem hermite_idTrip {s q m ν : ℕ} {a σ : ℝ}
    (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ)) (str : P.Strong a q)
    (i : Fin s) (g : G s ℤ) (t : ℤ) (ℓ : ℕ) (hl : ℓ.Prime) (hm : m ≤ ℓ) (ht : (ℓ : ℤ) ∣ t) :
    IdTrip P ℓ
      (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val))
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|) + Real.log (1 + (ℓ : ℝ) * m * ν))
      (10 * (s : ℝ)^3 * σ / a) := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have map : red ℓ (matrix (m := m) (ν := ν) t) = matrix 0 := by
    have z : (Int.castRingHom (ZMod ℓ)) t = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ht
    rw [red, matrix_map, z]
  rw [show (ℓ : ℝ) * m * ν = ℓ * (Fintype.card (Slot m ν) : ℝ) by simp [Slot, mul_assoc]]
  refine correct (fit.good P str i g t) ℓ ?_ ?_
  · rw [map, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    refine Hermite.det_ne_zero ?_ _
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le hm),
      ZMod.val_natCast_of_lt (k.isLt.trans_le hm)] at hv
    exact Fin.ext hv
  · intro j k ne
    rw [map]
    apply fundamental_off
    intro eq
    exact ne (by rw [eq])

end OAI.NumberTheory.ABC.Effective.Fold
