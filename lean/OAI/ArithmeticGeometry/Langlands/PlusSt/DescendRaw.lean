module

public import OAI.ArithmeticGeometry.Langlands.PlusSt.RawFrame
public import OAI.LinearAlgebra.Langlands.Descend

/-!
# Descending raw frames to smaller coefficient fields
-/

public section
set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.PlusSt

open NumberTheory.Langlands

open Filter LinearAlgebra.Langlands.Descend
open scoped TensorProduct

variable [FF.Theory] {p : ℕ} [Fact p.Prime]
    {R L : Type} [Field R] [Algebra ℚ_[p] R] [Field L] [Algebra ℚ_[p] L] (e : L →ₐ[ℚ_[p]] R)
    {ι : Type}

lemma lift_phi (x : Matrix ι ι (L ⊗[ℚ_[p]] Poly p)) :
    (x.map (phiL p L)).map (lift e) = (x.map (lift e)).map (phiL p R) :=
  lift_map_matrix e (phi p) x

lemma lift_diff (x : Matrix ι ι (L ⊗[ℚ_[p]] Poly p)) :
    (x.map (diffL p L)).map (lift e) = (x.map (lift e)).map (diffL p R) :=
  lift_mapₗ_matrix e (diff p) x

lemma lift_galois (g : Gp p) (x : Matrix ι ι (L ⊗[ℚ_[p]] Poly p)) :
    (x.map (galoisL p L g)).map (lift e) = (x.map (lift e)).map (galoisL p R g) :=
  lift_map_matrix e (galois p g) x

lemma lift_t : lift e (tL p L) = tL p R := lift_right ..

lemma lift_tid [DecidableEq ι] (w : ℕ) :
    (tL p L ^ w • (1 : Matrix ι ι (L ⊗[ℚ_[p]] Poly p))).map (lift e) = tL p R ^ w • 1 := by
  rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
    map_pow, lift_t]

variable [DecidableEq ι] [Fintype ι] {H : Type} {w : ℕ} {F N : Matrix ι ι R}
    {j : H → Gp p} {ρ : H → Matrix ι ι R}

/-- Change the group, then descend coefficients for a period frame.
A single finite set suffices for all smaller groups. -/
lemma RawFrame.descend (x : RawFrame w F N j ρ) :
    ∀ᶠ S : Finset R in atTop,
      ∀ (L : Type) [Field L] [Algebra ℚ_[p] L] (e : L →ₐ[ℚ_[p]] R), ↑S ⊆ Set.range e →
      ∀ (F' N' : Matrix ι ι L), F'.map e = F → N'.map e = N →
      ∀ (H' : Type) (r : H' → H) (ρ' : H' → Matrix ι ι L),
        (∀ g, (ρ' g).map e = ρ (r g)) →
        Nonempty (RawFrame w F' N' (fun g => j (r g)) ρ') := by
  filter_upwards [eventually_tensor_matrix x.P, eventually_tensor_matrix x.Q] with
    S h₁ h₂ L _ _ e he F' N' hF hN H' r ρ' hρ
  obtain ⟨P, hP⟩ := h₁ L e he
  obtain ⟨Q, hQ⟩ := h₂ L e he
  refine ⟨⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_, fun g => ?_⟩⟩
  all_goals apply matrix_injective e; beta_reduce
  · rw [Matrix.map_mul, lift_tid, hP, hQ, x.PQ]
  · rw [Matrix.map_mul, lift_tid, hP, hQ, x.QP]
  · rw [lift_phi, Matrix.map_mul, lift_algebraMap_matrix, hP, hF, x.phi_P]
  · rw [Matrix.map_mul, lift_phi, Matrix.map_smul _ _ (map_smul _ _),
      lift_algebraMap_matrix, hQ, hF, x.phi_Q]
  · rw [lift_diff, Matrix.map_mul, lift_algebraMap_matrix, hP, hN, x.diff_P]
  · rw [lift_diff, Matrix.map_neg _ (map_neg _), Matrix.map_mul,
      lift_algebraMap_matrix, hQ, hN, x.diff_Q]
  · rw [lift_galois, Matrix.map_mul, lift_algebraMap_matrix, hρ, hP, x.galois_P]

end OAI.ArithmeticGeometry.Langlands.PlusSt
