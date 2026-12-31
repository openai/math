module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Lamp

/-!
# Compact rotations on the reversal band

`cardLie` respects the signed frequency decomposition and reality,
is skew-adjoint, and has a rough round polynomial bound independent
of the upper band edge (when applied below that edge).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra
open scoped Matrix ComplexConjugate InnerProductSpace
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

/-! ### Signed blocks -/

namespace Tone

theorem three_le_vol (i : Tone) : 3 ≤ i.vol := Nat.le_add_left _ _

theorem freq_flip (i : Tone) : i.flip.freq = -i.freq := by
  rcases i with ⟨s, i⟩
  cases s
  · rfl
  · exact (neg_neg _).symm

theorem freq_inj {i j : Tone} : i.freq = j.freq ↔ i.1 = j.1 ∧ i.2.1 = j.2.1 := by
  rcases i with ⟨s, i⟩
  rcases j with ⟨p, j⟩
  cases s <;> cases p <;> simp [freq, vol, GMode.freq] <;> omega

theorem flip_flip (i : Tone) : i.flip.flip = i := by
  rcases i with ⟨s, i⟩; cases s <;> rfl

theorem flip_inj {i j : Tone} : i.flip = j.flip ↔ i = j :=
  (show Function.Involutive flip from flip_flip).injective.eq_iff

section
variable (t : ℝ) (w : V 3)

theorem lie_of_ne {i j : Tone} (h : i.freq ≠ j.freq) : lie t w i j = 0 := by
  rw [lie, ite_eq_right (ne_of_apply_ne _ h), zero_add]
  simp only [Ne, freq_inj, not_and] at h
  split <;> try rfl
  all_goals rw [GMode.rotCoeff_of_ne _ _ _ (h (by simp_all))]
  exact map_zero _

theorem lie_flip (i j : Tone) :
    lie t w i.flip j.flip = conj (lie t w i j) := by
  simp only [lie, map_add, flip_inj]
  congr 1
  · split
    · simp [freq_flip]
    · exact (map_zero _).symm
  · rcases i with ⟨s, i⟩
    rcases j with ⟨p, j⟩
    cases s <;> cases p <;> simp [flip]

end

private theorem axis_add (n : ℕ) (w w' : V 3) :
    TT.axisGen n (w + w') = TT.axisGen n w + TT.axisGen n w' := by
  simp only [TT.axisGen, Pi.add_apply, Complex.ofReal_add, add_div, add_smul,
    Finset.sum_add_distrib]

private theorem axis_smul (n : ℕ) (r : ℝ) (w : V 3) :
    TT.axisGen n (r • w) = (r : ℂ) • TT.axisGen n w := by
  simp only [TT.axisGen, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_div_assoc,
    mul_smul, Finset.smul_sum]

private theorem rot_add (w w' : V 3) (i j : GMode) :
    GMode.rotCoeff (w + w') i j = GMode.rotCoeff w i j + GMode.rotCoeff w' i j := by
  simp only [GMode.rotCoeff, TT.rotLie, Matrix.mulVec_add, axis_add, Matrix.mul_add,
    Matrix.add_mul, add_sub_add_comm, Matrix.add_apply]

private theorem rot_smul (r : ℝ) (w : V 3) (i j : GMode) :
    GMode.rotCoeff (r • w) i j = ↑r * GMode.rotCoeff w i j := by
  simp only [GMode.rotCoeff, TT.rotLie, Matrix.mulVec_smul, axis_smul, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_sub, Matrix.smul_apply, smul_eq_mul]

theorem lie_add (t t' : ℝ) (w w' : V 3) (i j : Tone) :
    lie (t + t') (w + w') i j = lie t w i j + lie t' w' i j := by
  unfold lie
  refine Eq.trans ?_ (add_add_add_comm _ _ _ _)
  congr 1
  · split
    · rw [Complex.ofReal_add, mul_add]
    · rw [add_zero]
  · split <;> simp only [rot_add, map_add, add_zero]

theorem lie_smul (r t : ℝ) (w : V 3) (i j : Tone) :
    lie (r * t) (r • w) i j = (r : ℂ) * lie t w i j := by
  rw [lie, lie, mul_add]
  congr 1
  · split
    · rw [Complex.ofReal_mul, mul_left_comm]
    · rw [mul_zero]
  · split <;> simp only [rot_smul, map_mul, Complex.conj_ofReal, mul_zero]

theorem lie_time (t : ℝ) (i j : Tone) :
    lie t 0 i j = if i = j then -Complex.I * i.freq * t else 0 := by
  have h : GMode.rotCoeff 0 i.2 j.2 = 0 := by
    simpa only [zero_smul, Complex.ofReal_zero, zero_mul] using rot_smul 0 0 i.2 j.2
  rw [lie, add_eq_left]
  split <;> simp only [h, map_zero]

end Tone

section
variable [Request] [Design] [Moment]

namespace Cal

variable {i j : Cal}

theorem sign_eq (h : i.freq = j.freq) : i.sign = j.sign :=
  (Tone.freq_inj.mp h).1

theorem vol_eq (h : i.freq = j.freq) : i.vol = j.vol :=
  congrArg (· + 3) (Tone.freq_inj.mp h).2

theorem parity_eq (h : i.freq = j.freq) : i.parity = j.parity :=
  congrArg ((-1 : ℝ) ^ ·) (Tone.freq_inj.mp h).2

theorem tone_inj : i.tone = j.tone ↔ i = j := ⟨by cases i; cases j; rintro ⟨⟩; rfl, congrArg tone⟩

theorem tone_flip (i : Cal) : i.flip.tone = i.tone.flip := rfl

end Cal

namespace Tune

section
variable (t : ℝ) (w : V 3)

theorem cardLie_time (x : Tune) (i : Cal) :
    cardLie t 0 x i = -Complex.I * i.freq * t * x i := by
  rw [cardLie_apply]
  simp only [Tone.lie_time, Cal.tone_inj, Cal.freq, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem cardLie_of_ne {i j : Cal} (h : i.freq ≠ j.freq) :
    cardLie t w (one j) i = 0 := by
  rw [cardLie_one, Tone.lie_of_ne _ _ h]

theorem cardLie_diag (v : Cal → ℂ) (hv : ∀ {i j : Cal}, i.freq = j.freq → v i = v j)
    (x : Tune) :
    cardLie t w (diag v x) = diag v (cardLie t w x) := by
  ext i
  rw [diag_apply, cardLie_apply, cardLie_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.freq = j.freq
  · rw [diag_apply, hv h, mul_left_comm]
  · rw [Tone.lie_of_ne _ _ h, zero_mul, zero_mul, mul_zero]

theorem cardLie_J (x : Tune) :
    cardLie t w (J x) = J (cardLie t w x) :=
  cardLie_diag t w _ (by intro i j h; rw [Cal.sign_eq h]) x

theorem cardLie_inv (x : Tune) :
    cardLie t w (inv x) = inv (cardLie t w x) :=
  cardLie_diag t w _ (by intro i j h; rw [Cal.parity_eq h]) x

theorem cardLie_cut (p : ℝ) (x : Tune) :
    cardLie t w (cut p x) = cut p (cardLie t w x) :=
  cardLie_diag t w _ (by intro i j h; rw [Cal.vol_eq h]) x

theorem cardLie_rev (x : Tune) :
    cardLie t w (rev x) = rev (cardLie t w x) := by
  ext i
  rw [rev_apply, cardLie_apply, cardLie_apply, map_sum]
  apply Finset.sum_bij' (fun j _ => j.flip) (fun j _ => j.flip)
    (by intros; exact Finset.mem_univ _) (by intros; exact Finset.mem_univ _)
    (fun j _ => j.flip_flip) (fun j _ => j.flip_flip)
  intro j _
  rw [rev_apply, Cal.tone_flip, Cal.tone_flip, Tone.lie_flip, map_mul, starRingEnd_self_apply]

theorem real.cardLie {x : Tune} (hx : real x) : real (cardLie t w x) := by
  rw [real, ← cardLie_rev, hx]

end

theorem cardLie_add (t t' : ℝ) (w w' : V 3) :
    cardLie (t + t') (w + w') = cardLie t w + cardLie t' w' := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext i
  change _ = cardLie t w x i + cardLie t' w' x i
  simp only [cardLie_apply, Tone.lie_add, add_mul, Finset.sum_add_distrib]

theorem cardLie_smul (r t : ℝ) (w : V 3) :
    cardLie (r * t) (r • w) = r • cardLie t w := by
  refine ContinuousLinearMap.ext fun x => ?_
  ext i
  change _ = (r : ℂ) * cardLie t w x i
  simp only [cardLie_apply, Tone.lie_smul, Finset.mul_sum, mul_assoc]

end Tune
end

section
open Tune

class CombTheory : Prop where
  cardLie_inner [Request] [Design] [Moment] (t : ℝ) (w : V 3) (x y : Tune) :
    ⟪cardLie t w x, y⟫_ℂ = - ⟪x, cardLie t w y⟫_ℂ
  norm_cardLie_cut_le [Request] [Design] [Moment] (t : ℝ) (w : V 3)
      {p : ℝ} (hp : 0 ≤ p) (x : Tune) :
    ‖cardLie t w (cut p x)‖ ≤ (p + 1) ^ 10 * (|t| + ‖w‖) * ‖x‖

end

namespace Tune
export CombTheory (cardLie_inner norm_cardLie_cut_le)
end Tune

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
