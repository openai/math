module
public import OAI.NumberTheory.BSD.C03.Slope.HN
public import OAI.NumberTheory.BSD.C03.Tensor
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.BSD.C03.Zero
import OAI.NumberTheory.BSD.C03.Ops
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Call residual

The residual is call at the mean slope; it measures deviation from
semistability. It also equals the maximum over thresholds of
`min call put`.

Under dominance (calls ordered forward, puts backward; same rank),
residuals differ by at most the mass increment.

Residual per rank never decreases on tensoring (positive ranks);
no convolution needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AC.Bundle

open ShaFiniteness Stage HeckeWeil.AR

variable {A : AC} (B C : A.Bundle)

def residual : ℝ := B.call (B.mass / B.rank)

theorem residual_nonneg : 0 ≤ B.residual := B.call_nonneg _

theorem Iso.residual_eq {B C : A.Bundle} (e : B ≅ᵦ C) :
    B.residual = C.residual := by
  rw [residual, residual, e.call_eq, e.mass_eq, e.rank_eq]

private theorem mass_residual_aux : B.mass = (B.mass / B.rank) * B.rank := by
  by_cases h : B.rank = 0
  · rw [h, mul_zero]
    exact A.degree_zero (rank_eq_zero.mp h)
  · rw [div_mul_cancel₀ _ h]

private theorem put_residual_aux {s : ℝ} (h : B.mass = s * B.rank) :
    B.put s = B.call s := by
  rw [B.put_eq, h, sub_add_cancel]

private theorem lower_residual_aux {s : ℝ} (h : B.mass = s * B.rank) (t) :
    min (B.call t) (B.put t) ≤ B.call s := by
  rcases le_total s t with hs|hs
  · exact min_le_of_left_le (B.D.antitone_call hs)
  · rw [← B.put_residual_aux h]
    exact min_le_of_right_le (B.D.monotone_put hs)

theorem le_residual (t : ℝ) : min (B.call t) (B.put t) ≤ B.residual :=
  B.lower_residual_aux B.mass_residual_aux t

theorem call_le_residual (s : ℝ) :
    B.call s ≤ B.residual + max (B.mass - s * B.rank) 0 := by
  rcases min_le_iff.mp (B.le_residual s) with h|h
  · exact h.trans (le_add_of_nonneg_right (le_max_right ..))
  · rw [B.put_eq, sub_add] at h
    exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl (le_max_left ..))

theorem call_eq_residual (s : ℝ) (h : B.mass = s * B.rank) :
    B.call s = B.residual := by
  apply le_antisymm
  · simpa [B.put_residual_aux h] using B.le_residual s
  · simpa [residual, B.put_residual_aux B.mass_residual_aux] using B.lower_residual_aux h (B.mass / B.rank)

theorem put_eq_residual (s : ℝ) (h : B.mass = s * B.rank) :
    B.put s = B.residual :=
  (B.put_residual_aux h).trans (B.call_eq_residual s h)

theorem residual_eq_zero_iff (s : ℝ) (h : B.mass = s * B.rank) :
    B.residual = 0 ↔ B.Semistable s := by
  rw [B.semistable_iff_slopes, SlopesLE, SlopesGE,
    B.call_eq_residual s h, B.put_eq_residual s h, and_self]

theorem Semistable.residual_eq {B : A.Bundle} {s} (h : B.Semistable s) :
    B.residual = 0 :=
  (B.residual_eq_zero_iff s h.1).mpr h

theorem residual_sub_le (hr : B.rank = C.rank)
    (hc : B.call ≤ C.call) (hp : C.put ≤ B.put) :
    |C.residual - B.residual| ≤ C.mass - B.mass := by
  have hm : 0 ≤ C.mass - B.mass := by
    have := hp 0
    rw [C.put_eq, B.put_eq] at this
    linarith [hc 0]
  rw [abs_sub_le_iff]
  constructor
  · let s := C.mass / C.rank
    have hs : C.mass = s * C.rank := C.mass_residual_aux
    have e : max (B.mass - s * B.rank) 0 = 0 :=
      max_eq_right (by rw [hr, ← hs]; linarith)
    have h := B.call_le_residual s
    rw [e] at h
    have := hp s
    rw [C.put_eq_residual s hs, B.put_eq, hr] at this
    linarith
  · let s := B.mass / B.rank
    have hs : B.mass = s * B.rank := B.mass_residual_aux
    have h := (hc s).trans (C.call_le_residual s)
    rw [B.call_eq_residual s hs, ← hr, ← hs, max_eq_left hm] at h
    linarith

/-- Residual monotonicity on tensoring (unnormalized form).
Just tensor a subobject attaining the residual of B. -/
theorem rank_mul_residual_le_tens [A.Tensor] :
    C.rank * B.residual ≤ (B ⊗ᵦ C).residual := by
  let s := B.mass / B.rank
  let t := C.mass / C.rank
  have hs : B.mass = s * B.rank := B.mass_residual_aux
  have ht : C.mass = t * C.rank := C.mass_residual_aux
  rw [← B.call_eq_residual s hs, ← call_eq_residual _ (s+t) (by
    rw [mass_tens, rank_tens, hs, ht]; ring)]
  let P := B.sub _ (B.good_strict s)
  have := C.flat.rightExact
  have he := (P ⊗ᵦ C).call_le_of_injective (B ⊗ᵦ C)
    (C.obj.tensRight.map_injective (B.short _ (B.good_strict s)).1)
    (s+t)
  refine le_trans ?_ he
  have he' := (P ⊗ᵦ C).le_call (P ⊗ᵦ C).good_top (s+t)
  rw [price_top] at he'
  change _ - _ * (P ⊗ᵦ C).rank ≤ _ at he'
  rw [mass_tens, rank_tens, mass_sub, rank_sub, price_strict, ht] at he'
  exact le_trans (le_of_eq (by ring)) he'

end OAI.NumberTheory.BSD.AC.Bundle
