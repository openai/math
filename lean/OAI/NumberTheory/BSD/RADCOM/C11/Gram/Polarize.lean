module
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Pencil
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym
import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos

/-!
# Polarization on Gaussian channels

From a `Ticket` deduce a trace-Frobenius inequality on every finite
family of channels, the key step in bounding Gram rank.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

variable {I : Type}
variable {p : Channel I → ℝ} {q : ThetaWord I → ℝ} {β : ℝ}

private theorem gi_twice (u : Channel I) : gi • (gi • u) = -u := by
  rw [smul_smul, show gi * gi = -1 by decide, neg_one_smul]

private theorem polar_gi (hi : ∀ u, p (gi • u) = p u) (u v) :
    polar p (gi • u) (gi • v) = polar p u v := by
  simp only [polar, ← smul_add, hi]

private theorem polar_gi_left (hp : Para p) (hi : ∀ u, p (gi • u) = p u) (u v) :
    polar p (gi • u) v = -polar p u (gi • v) := by
  rw [← polar_gi hi, gi_twice, hp.polar_neg_left]

namespace Ticket

private theorem add_left' (h : Ticket p β q) (L u w v) :
    polar q L (mixed (u+w) v) = polar q L (mixed u v) + polar q L (mixed w v) := by
  rw [polar_comm, h.add_left, polar_comm _ _ L, polar_comm _ (mixed w v) L]

private theorem add_right' (h : Ticket p β q) (L u v w) :
    polar q L (mixed u (v+w)) = polar q L (mixed u v) + polar q L (mixed u w) := by
  rw [polar_comm, h.add_right, polar_comm _ _ L, polar_comm _ (mixed u w) L]

private theorem twist_both (h : Ticket p β q) (u v L) :
    polar q (mixed (gi • u) (gi • v)) L = polar q (mixed u v) L := by
  rw [h.twist, gi_twice]
  have h₁ := h.add_right u 0 0 L
  have h₂ := h.add_right u (-v) v L
  rw [add_zero] at h₁
  rw [neg_add_cancel] at h₂
  linarith

private theorem polar_first (h : Ticket p β q) (u w v) :
    polar q (mixed u v) (mixed w v) = polar p u w * p v := by
  have he := h.para.polar_self (mixed (u+w) v)
  rw [h.add_left, h.add_left', h.add_left', h.para.polar_self, h.para.polar_self,
    h.norm_mixed, h.norm_mixed, h.norm_mixed, polar_comm _ (mixed w v)] at he
  rw [← plus_two_polar p, smul_eq_mul] at he
  linarith

theorem polar_four (h : Ticket p β q) (u w v z) :
    polar q (mixed u v) (mixed w z) + polar q (mixed w v) (mixed u z)
      = 2 * polar p u w * polar p v z := by
  have he := h.polar_first u w (v+z)
  rw [h.add_right, h.add_right', h.add_right', h.polar_first, h.polar_first,
    polar_comm _ (mixed u z), ← plus_two_polar p, smul_eq_mul] at he
  linarith

theorem polar_twisted (h : Ticket p β q)
    (hp : Para p) (hi : ∀ u, p (gi • u) = p u) (u w v z) :
    polar q (mixed u v) (mixed w z) +
        polar q (mixed (gi • u) v) (mixed (gi • w) z)
      = 2 * (polar p u w * polar p v z + polar p u (gi • w) * polar p v (gi • z)) := by
  rw [h.twist]
  have he := h.polar_four u (gi • w) (gi • v) z
  rw [h.twist_both, polar_gi_left hp hi] at he
  linarith [h.polar_four u w v z]

end Ticket

variable {J : Type} [Fintype J]

/-- Squared Frobenius norm of the skew cross block is at most that
of the diagonal block. Apply cone self-duality to polar matrices
on two concatenated channel families. -/
private theorem sum_twist_le (hp : Para p) (hi : ∀ u, p (gi • u) = p u)
    (hp0 : ∀ u, 0 ≤ p u) (u : J → Channel I) :
    (∑ i, ∑ j, polar p (u i) (gi • u j) ^ 2) ≤ ∑ i, ∑ j, polar p (u i) (u j) ^ 2 := by
  have h := Energy.SymMat.dot_nonneg
    (hp.polarMat_nonneg hp0 (Sum.elim u (fun i => gi • u i)))
    (hp.polarMat_nonneg hp0 (Sum.elim u (fun i => -(gi • u i))))
  simp only [Energy.SymMat.dot_entries, polarMat_mat, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, hp.polar_neg_left, hp.polar_neg_right,
    polar_gi hi, neg_neg] at h
  simp only [polar_gi_left hp hi, neg_mul, mul_neg, neg_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  simp only [sq]
  linarith

theorem Ticket.trace_sq (h : Ticket p β q)
    (hp : Para p) (hi : ∀ u, p (gi • u) = p u)
    (hp0 : ∀ u, 0 ≤ p u) (hβ : 0 ≤ β) (u : J → Channel I) :
    β * (∑ i, p (u i)) ^ 2 ≤ 4 * ∑ i, ∑ j, polar p (u i) (u j) ^ 2 := by
  have h₁ := h.lower (∑ i, mixed (u i) (u i))
  simp only [map_sum, b_mixed hp, hp.polar_self, h.para.sum] at h₁
  have h₂ := le_trans (mul_nonneg hβ (sq_nonneg _))
    (h.lower (∑ i, mixed (gi • u i) (u i)))
  rw [h.para.sum] at h₂
  refine (le_add_of_le_of_nonneg h₁ h₂).trans ?_
  simp only [← Finset.sum_add_distrib, h.polar_twisted hp hi]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← sq]
  linarith [sum_twist_le hp hi hp0 u]

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
