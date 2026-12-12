module

public import OAI.NumberTheory.ABC.Effective.Line.DerivativeBound
public import OAI.NumberTheory.ABC.Effective.Line.ValuationBounds
import OAI.NumberTheory.ABC.Effective.Line.GaussDerivation
import OAI.NumberTheory.ABC.Witt.WeightsBasic

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt OAI.RingTheory MvPolynomial Filter Gauss

section

variable {σ K Γ : Type} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} [NeZero s] (p : ℕ) [Fact p.Prime]
variable {t : Γ}

private noncomputable def data [CharP K p] (M : ℕ)
    (v : LogValuation (WP σ s K) Γ) (hv : BaseGeneric v) (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) :
    Valued.Data σ s M p K Γ where
  t := ↑t
  nonneg := by exact_mod_cast ht
  μ := μ p v (M • t)
  faithful _ := μ_faithful ..
  enlarge k := μ_enlarge p v _ (nsmul_nonneg ht _) k.val
  slot n x := by
    rw [← WithBot.coe_nsmul]
    apply μ_le_of_degree p v _ hv (nsmul_nonneg ht _) ht hX
    exact Deg.X (by rw [Nat.cast_pow]; exact le_rfl)
  tangent i k f := by
    rw [← WithBot.coe_nsmul, mul_comm M, mul_smul]
    exact μ_tangent p v _ hv i k f
  free := μ_free p v _ hv (nsmul_nonneg ht _)
  base hL hf hd := by
    have h := μ_base p v (M • t) hv (nsmul_nonneg ht _) (by exact_mod_cast hL) hf hd
    exact ⟨(h s).ge, (h 0).le⟩
  recover := μ_recover p v _ hv

private lemma weight_bound {T P w : ℕ} (ht : 0 < t) {a : WithBot Γ}
    (ha : a ≤ ↑((T * P) • t))
    (h : 0 ≤ a + ↑(-(w • (T + 1) • t)) + ↑(P • t)) :
    w ≤ P ∧ 0 ≤ a + ↑(P • t) := by
  constructor
  · replace h := h.trans (add_le_add (add_le_add ha le_rfl) le_rfl)
    rw [add_right_comm, ← WithBot.coe_add, ← WithBot.coe_add,
      ← WithBot.coe_zero, WithBot.coe_le_coe, ← sub_eq_add_neg, sub_nonneg] at h
    rw [smul_comm w, mul_smul, ← succ_nsmul,
      nsmul_le_nsmul_iff_right (Nat.succ_ne_zero T), nsmul_le_nsmul_iff_left ht] at h
    exact h
  · refine h.trans (add_le_add (add_le_of_nonpos_right ?_) le_rfl)
    rw [← WithBot.coe_zero, WithBot.coe_le_coe, Left.neg_nonpos_iff]
    exact nsmul_nonneg (nsmul_nonneg ht.le _) _

end

/-- Large invariant derivative via the valued estimate. -/
public theorem derivativeBound (h : Valued.Estimate) (σ : Type) [Fintype σ]
    (s T : ℕ) [NeZero s] : ∀ᶠ p in atTop, DerivativeBound σ s T p := by
  let k : Fin s := ⟨s - 1, Nat.sub_lt (NeZero.pos _) Nat.one_pos⟩
  refine (h σ s (T + 1) T k).mono ?_
  intro p hp _ K _ _ _ Γ _ _ _ t ht v hv hX f hf hd
  let P := p ^ (s - 1)
  have hμ : 0 ≤ μ p v ((T + 1) • t) s f + ↑(P • t) := by
    rw [WithBot.coe_nsmul]
    exact (le_max_left _ _).trans (hp (data p (T + 1) v hv ht.le hX) hf hd)
  obtain ⟨m, he⟩ := v.exists_eq_mvGauss (radius p ((T + 1) • t) s) (translate p f)
  change v (coeff m (translate p f)) + _ = _ at he
  rw [μ, LogValuation.comap_apply, ← he, weight_radius, coeff_translate] at hμ
  have hdeg : Deg (wt p) (T * P : ℕ) (invDeriv p m f) := by
    rw [Nat.cast_mul, show (P : ℝ) = (p : ℝ) ^ (s - 1) by simp [P]]
    exact degree_invDeriv p hd m
  obtain ⟨hm, hb⟩ := weight_bound ht (val_le_of_degree p v hv ht.le hX hdeg) hμ
  rw [← Nat.cast_le (α := ℝ), cast_weight_wtNat] at hm
  exact ⟨m, by simpa [P] using hm, hb⟩

end OAI.NumberTheory.ABC.Effective.Line
