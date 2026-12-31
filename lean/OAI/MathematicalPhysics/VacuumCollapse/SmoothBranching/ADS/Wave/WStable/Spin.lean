module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Comb
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseTTRotate

/-!
# Compact rotations on the reversal band (proofs)

We want a bound on a signed frequency cut which doesn't depend
on the cutoff of the ambient band. We could use sharp block estimates;
here a polynomial entry bound suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

public section
noncomputable section

open scoped ComplexConjugate InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

theorem Tone.lie_skew (t : ℝ) (w : V 3) (i j : Tone) :
    conj (lie t w i j) = -lie t w j i := by
  rw [lie, lie, map_add, neg_add]
  congr 1
  · by_cases h : i = j
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero, neg_zero]
  · rcases i with ⟨s, i⟩
    rcases j with ⟨r, j⟩
    cases s <;> cases r <;> simp only [GMode.rotCoeff_skew, map_neg, map_zero, neg_zero]

variable [Request] [Design] [Moment]

namespace Cal

private def box (p : ℝ) : Finset Cal := Finset.univ.filter fun i => i.vol ≤ p

private theorem mem_box (p : ℝ) (i : Cal) : i ∈ box p ↔ i.vol ≤ p := by
  rw [box, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

private abbrev Ix (p : ℝ) := Fin (⌊p⌋₊ + 2)

private def addr (p : ℝ) : box p ↪ Sense × Ix p × Ix p × Ix p where
  toFun
  | ⟨⟨⟨s, n, i, j⟩, _⟩, h⟩ =>
    have hn : n + 3 ≤ ⌊p⌋₊ := Nat.le_floor ((mem_box ..).mp h)
    (s, ⟨n, by omega⟩, ⟨i, by omega⟩, ⟨j, by omega⟩)
  inj' := by
    rintro ⟨⟨⟨s, n, i, j⟩, h⟩, _⟩ ⟨⟨⟨s', n', i', j'⟩, h'⟩, _⟩ H
    simp only [Prod.mk.injEq, Fin.mk.injEq] at H
    rcases H with ⟨rfl, rfl, hi, hj⟩
    cases Fin.ext hi
    cases Fin.ext hj
    rfl

private theorem three {p : ℝ} {i : Cal} (hi : i ∈ box p) : 3 ≤ p :=
  (show (3 : ℝ) ≤ i.vol by exact_mod_cast Tone.three_le_vol i.tone).trans
    ((mem_box ..).mp hi)

private theorem card_box {p : ℝ} : ((box p).card : ℝ) ≤ (p + 1)^4 := by
  rcases (box p).eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp only [h, Finset.card_empty, Nat.cast_zero]
    positivity
  have hp := three hi
  have h := Fintype.card_le_of_injective _ (addr p).injective
  simp only [Fintype.card_coe, Fintype.card_prod, Ix, Fintype.card_fin,
    show Fintype.card Sense = 2 by decide] at h
  refine (Nat.cast_le (α := ℝ)).mpr h |>.trans ?_
  push_cast
  have hn : (⌊p⌋₊ : ℝ) ≤ p := Nat.floor_le (zero_le_three.trans hp)
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hp
  calc
    _ ≤ 2 * ((3 + x + 2) * ((3 + x + 2) * (3 + x + 2))) := by gcongr
    _ ≤ _ := by
      rw [add_comm 3 x, add_assoc x 3 2, add_assoc x 3 1, ← pow_three]
      rw [← sub_nonneg]; ring_nf; positivity

private theorem entry {p : ℝ} (t : ℝ) (w : V 3) {i : Cal} (hi : i ∈ box p) (j : Cal) :
    ‖Tone.lie t w i.tone j.tone‖ ≤ (p + 1)^2 * (|t| + ‖w‖) := by
  have hp := three hi
  have hp2 : 2 * p ≤ (p + 1)^2 := by linarith only [sq_nonneg p]
  have hv := (mem_box ..).mp hi
  have hr : ‖GMode.rotCoeff w i.tone.2 j.tone.2‖ ≤ (p + 1)^2 * ‖w‖ := by
    refine (GMode.norm_rotCoeff_le ..).trans ?_
    simp only [vol, Tone.vol, GMode.freq] at hv
    push_cast at hv
    have hs : Real.sqrt (↑(3 : ℕ)) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    calc
      _ ≤ ((i.tone.2.1 : ℝ) + 2) * (2 * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((rad_le w).trans
          (mul_le_mul_of_nonneg_right hs (norm_nonneg _))) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith only [hv, hp2]
  rw [Tone.lie, mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · split
    · simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_eq_abs]
      rw [← freq, abs_freq_real]
      gcongr
      linarith only [hp, hv, hp2]
    · rw [norm_zero]; positivity
  · split
    · exact hr
    · rwa [RCLike.norm_conj]
    · rw [norm_zero]; positivity

end Cal

open Cal Tune

private theorem inner_skew (t : ℝ) (w : V 3) (x y : Tune) :
    ⟪cardLie t w x, y⟫_ℂ = - ⟪x, cardLie t w y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, cardLie_apply, map_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Tone.lie_skew]
  ring

private theorem expand_cut (p : ℝ) (x : Tune) :
    cut p x = ∑ i ∈ box p, x i • Tune.one i := by
  rw [← sum_one (cut p x), box, Finset.sum_filter]
  simp only [cut_apply, ite_smul, zero_smul]

private theorem box_bound {E : Type} [SeminormedAddCommGroup E] {p : ℝ}
    (f : Cal → E) {K : ℝ} (hK : 0 ≤ K) (h : ∀ j ∈ box p, ‖f j‖ ≤ K) :
    ‖∑ j ∈ box p, f j‖ ≤ (p + 1)^4 * K := by
  exact (norm_sum_le_of_le _ h).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card_box hK)

private theorem entry_cut {p : ℝ} (t : ℝ) (w : V 3) (x : Tune) {i : Cal} (hi : i ∈ box p) :
    ‖cardLie t w (cut p x) i‖ ≤
      (p + 1)^4 * ((p + 1)^2 * (|t| + ‖w‖) * ‖x‖) := by
  rw [cardLie_apply]
  simp only [cut_apply, mul_ite, mul_zero, ← Finset.sum_filter]
  rw [← box]
  refine box_bound _ (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (entry t w hi j) (PiLp.norm_apply_le x j) (norm_nonneg _) (by positivity)

omit [Request] [Design] [Moment] in
theorem combTheoryProof : CombTheory where
  cardLie_inner := inner_skew
  norm_cardLie_cut_le t w p _ x := by
    have h : cut p (cardLie t w (cut p x)) = cardLie t w (cut p x) := by
      rw [← cardLie_cut, cut_cut, min_self]
    rw [← h, expand_cut]
    have e : (p + 1)^10 * (|t| + ‖w‖) * ‖x‖ =
        (p + 1)^4 * ((p + 1)^4 * ((p + 1)^2 * (|t| + ‖w‖) * ‖x‖)) := by ring
    rw [e]
    refine box_bound _ (by positivity) fun i hi => ?_
    rw [norm_smul, Tune.norm_one, mul_one]
    exact entry_cut t w x hi

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.combTheoryProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
