module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Several

/-!
Box approximation, final bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

open Real

/-- Quantitative integer approximation of boxes, with bounded integer half-space data. -/
theorem boxes :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι]
      (Q : Box ι) (ε : ℝ), 0 < ε → ε < 1/2 →
      ∃ (n : ℕ) (f : Output ι), Grid (exp (((Fintype.card ι:ℝ)/ε)^C)) n f ∧
        log (1+n) ≤ ((Fintype.card ι:ℝ)/ε)^C ∧
        wrong (bit (region Q)) f ≤ ε := by
  obtain ⟨C,hC,h⟩ := boxes_real
  refine ⟨C+4,by omega,?_⟩
  intro ι _ _ Q ε he he'
  obtain ⟨n,f,r,hn,hf⟩ := h ι Q ε he he'
  let k : ℝ := Fintype.card ι
  let P := k/ε
  have hk : 1 ≤ k := by unfold k; exact_mod_cast Fintype.card_pos (α := ι)
  have hp : 2 ≤ P := (le_div_iff₀ he).mpr (by linarith)
  have kp : k ≤ P := (le_div_iff₀ he).mpr (by nlinarith)
  let M := 4*P * exp (P^C)
  have hex : 1 ≤ exp (P^C) := one_le_exp_iff.mpr (by positivity)
  have hm : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) hex
  have ht : 4*P^2 + P^C ≤ P^(C+4) := calc
    _ ≤ 2 * P^(C+3) := by
      rw [two_mul]
      apply add_le_add
      · apply le_trans (show 4*P^2 ≤ P^2*P^2 by gcongr; nlinarith)
        rw [← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      · exact pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := by rw [pow_succ' P (C+3)]; gcongr
  have hz : k*M + 1 ≤ exp (P^(C+4)) := calc
    _ ≤ (4*P^2 + 1)*exp (P^C) := by
      dsimp only [M]
      rw [← mul_assoc,add_mul,one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) hex
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
      rw [← exp_add]; gcongr
  obtain ⟨g,hg,u⟩ := round_grid hm hz r
  change 1 + _ ≤ exp (P^C) at hn
  refine ⟨n,g,hg,?_,?_⟩
  · apply le_trans ((log_le_iff_le_exp (by positivity)).mpr hn)
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have uu : wrong f g ≤ ε/2 := u.trans ((div_le_iff₀ (by linarith)).mpr (calc
    (n:ℝ)*(k+1) ≤ exp (P^C) * (2*k) := by gcongr <;> linarith
    _ = ε/2*M := by
      unfold M
      rw [show k = P*ε from (div_mul_cancel₀ k he.ne').symm]
      ring))
  apply le_trans _ ((add_le_add hf uu).trans (by linarith))
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro x hx
  simp only [_root_.Set.mem_ofPred_eq,mem_union] at *
  grind

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya
