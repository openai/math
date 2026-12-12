module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReciprocalBound

/-! Reciprocal neighborhoods.
Inverse proof adapting PeriodRelations.Arch.Analysis. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Real OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

theorem back_inv {b k K : ℝ} (slack : 2*b+1+k ≤ K) (pay : b+1 ≤ K)
    {z w : ℂ} (gap : exp (-b) ≤ ‖z‖) (h : dist w z < exp (-K)) :
    dist w⁻¹ z⁻¹ < exp (-k) := by
  have low : exp (-(b+1)) ≤ ‖w‖ := by
    have s : 2 * exp (-(b+1)) ≤ exp (-b) :=
      (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_nonneg _)).trans_eq
        (by rw [← exp_add]; ring_nf)
    have a := dist_triangle z w 0
    rw [dist_comm z w, dist_zero_right, dist_zero_right] at a
    linarith [exp_le_exp.mpr (neg_le_neg pay)]
  have hz : z ≠ 0 := norm_pos_iff.mp ((exp_pos _).trans_le gap)
  have hw : w ≠ 0 := norm_pos_iff.mp ((exp_pos _).trans_le low)
  rw [dist_inv_inv₀ hw hz, div_lt_iff₀ (by positivity)]
  refine h.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul low gap (exp_nonneg _) (norm_nonneg _)) (exp_nonneg _)))
  rw [← exp_add, ← exp_add, exp_le_exp]; linarith

variable {ι : Type} [Fintype ι]

lemma reaches_back {c z a : ι → ℂ} (hc : Signs c)
    (f : Flip c (fun _ => blue) z a)
    {K b H ρ : ℝ} (gap : ∀ i, exp (-b) ≤ ‖a i - blue‖)
    (b1 : 1 ≤ b) (pay : 4*b ≤ K) (r : Packets (omega a (2*K)) H ρ) :
    Reaches (omega z (K/2+K/2)) (inversionLoss (Fintype.card ι) * H) ρ := by
  refine blue_reaches hc ?_ r.reaches
  intro x y g h
  refine (dist_pi_lt_iff (exp_pos _)).mpr fun i => ?_
  rw [g.symm.formula i, f.symm.formula i, dist_add_right]
  refine back_inv (K:=2*K) (by linarith) (by linarith) (gap i) ?_
  rw [dist_sub_right]
  exact (dist_pi_lt_iff (exp_pos _)).mp h i

lemma shifted (x : ℂ) (hx : ‖x‖ ≤ 1) : ‖x + blue‖ ≤ 3 ∧ 1 ≤ (x + blue).im := by
  constructor
  · exact (norm_add_le ..).trans (by simp [blue]; linarith)
  · simp [blue]; linarith [(abs_le.mp (Complex.abs_im_le_norm x)).1]

lemma choose_flip (z : ι → ℂ) :
    ∃ c a, Signs c ∧ Flip c (fun _ => blue) z a ∧ ‖a‖ ≤ 3 ∧ ∀ i, 1 ≤ (a i).im := by
  choose c hc hg using show ∀ i, ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ 1 ≤ ‖z i - c‖ from by
    intro i
    by_cases h : 1 ≤ ‖z i - 1‖
    · exact ⟨1,.inl rfl,h⟩
    refine ⟨-1,.inr rfl,?_⟩
    have d := dist_triangle (1 : ℂ) (z i) (-1)
    rw [dist_comm 1 (z i),dist_eq_norm,sub_neg_eq_add,one_add_one_eq_two,Complex.norm_ofNat,
      dist_eq_norm,dist_eq_norm] at d
    linarith
  have b (i) := shifted (z i - c i)⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (hg i))
  exact ⟨c,_,hc,fun i => by
      rw [add_sub_cancel_right]
      exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le (hg i))),
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => (b i).1),
    fun i => (b i).2⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
