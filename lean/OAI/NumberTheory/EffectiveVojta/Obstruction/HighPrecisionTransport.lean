module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.ShiftCongruences
public import OAI.NumberTheory.ABC.Transport.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.ABC.Transport.Good
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Leakage and height after high precision correction

Lift the correction factor of `ShiftCongruences` entrywise to integers.
Except possibly in the last rows at a node, its support is local to
that node. Counting the exceptional rows bounds the leakage. Choosing
least residues bounds the logarithmic height of the matrix.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision

open ABC.Transport Hermite ABC.Decoder Transcendence.MatrixApprox Matrix Real

variable {m ν b : ℕ}

private theorem count (m ν b : ℕ) (V : Type) [Fintype V] :
    Fintype.card {i : Slot m ν × V // ν < i.1.2.val + b} ≤ m * b * Fintype.card V := by
  let f (i : {i : Slot m ν × V // ν < i.1.2.val + b}) : Slot m b × V :=
    ((i.val.1.1, ⟨ν - i.val.1.2.val, by have := i.property; omega⟩), i.val.2)
  have hf : Function.Injective f := by
    intro i j e
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    exact Subtype.ext (Prod.ext (Prod.ext e.1.1 (Fin.ext (by omega))) e.2)
  simpa only [Slot, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

variable {G : Type} {D : ℝ}

/-- Leakage of a banded lift (at an arbitrary packet prime). -/
private theorem leaks (hν : 0 < ν) {p : ℕ} [Fact p.Prime] {P : Packet G p}
    (dim : (Fintype.card P.V : ℝ) ≤ D * Fintype.card P.B)
    (y : Fin m → G) {B : Matrix (Slot m ν) (Slot m ν) ℤ} (band : Banded b B) :
    Leaks P (fun j => y j.1) (fun j => y j.1) B (D * b / ν) := by
  refine (LowRank.of_rows (fun i => ν < i.1.2.val + b) ?_).mono ?_
  · rintro ⟨i,v⟩ ⟨j,w⟩ h
    rw [discrepancy_apply]
    simp only [Function.comp_apply]
    by_cases e : i.1 = j.1
    · rw [e, sub_self, mul_zero]
    · rw [red_apply, band i j (le_of_not_gt h) e, Int.cast_zero, zero_mul]
  · calc
      _ ≤ (m : ℝ) * b * Fintype.card P.V := by exact_mod_cast count m ν b P.V
      _ ≤ (m : ℝ) * b * (D * Fintype.card P.B) :=
        mul_le_mul_of_nonneg_left dim (by positivity)
      _ = _ := by
        simp only [Slot, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        field_simp

variable [Mul G] {W : PacketSys G} {ℓ : ℕ}

/-- Correct an integral Hermite transport to simulate another, or the identity.
`D` bounds the packet dimension ratio (ambient/detected). -/
public theorem correct (hm : 0 < m) (hν : 0 < ν) (hb : 0 < b) (hp : ℓ.Prime)
    (large : m ≤ ℓ)
    (dim : ∀ (p : ℕ) [Fact p.Prime], (Fintype.card (W p).V : ℝ) ≤ D * Fintype.card (W p).B)
    {x : Slot m ν → G} (y : Fin m → G) {t₀ t : ℤ} {h l : ℝ}
    (ordinary : Good W x (fun j => y j.1) (matrix t) h l)
    (ht : (ℓ : ℤ) ∣ t₀ - t) {R₀ : Matrix (Slot m ν) (Slot m ν) ℤ}
    (target : R₀ = matrix t₀ ∨ t₀ = 0 ∧ R₀ = 1) :
    ∃ R, Good W x (fun j => y j.1) R (h + (log m + log ν + b * log ℓ)) (l + D * b / ν) ∧
      red (ℓ^b) R = red (ℓ^b) R₀ := by
  obtain ⟨A, unit, band, eq⟩ := factor hp large b ht target
  have hℓ := hp.pos
  let : Fact (1 < ℓ^b) := ⟨one_lt_pow₀ hp.one_lt hb.ne'⟩
  let : NeZero (ℓ^b) := ⟨by positivity⟩
  let B : Matrix (Slot m ν) (Slot m ν) ℤ := .of fun i j => ↑(A i j).val
  have redB : red (ℓ^b) B = A := by
    ext
    simp only [red_apply, B, of_apply, Int.cast_natCast, ZMod.natCast_zmod_val]
  have bandB : Banded b B := by
    intro i j h off
    simp [B, band i j h off]
  refine ⟨B * matrix t, ordinary.trans ?_, by rw [red_mul, redB, eq]⟩
  apply Good.mk'
  · intro z
    rw [← redB, Matrix.isUnit_iff_isUnit_det] at unit
    apply unit.ne_zero
    have map : (red (ℓ^b) B).det = (Int.castRingHom (ZMod (ℓ^b))) B.det :=
      ((Int.castRingHom (ZMod (ℓ^b))).map_det B).symm
    rw [map, z, map_zero]
  · intro i
    have small (j) : |(B i j : ℝ)| ≤ (ℓ : ℝ)^b := by
      simp only [B, of_apply, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (A i j).val_lt.le
    refine (Finset.sum_le_sum (fun j _ => small j)).trans ?_
    rw [exp_add, exp_add, exp_nat_mul, exp_log (by positivity), exp_log (by positivity),
      exp_log (by positivity)]
    simp [Slot]
  · exact Filter.Eventually.of_forall fun p _ g => leaks hν (dim p) (fun i => g * y i) bandB

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision
