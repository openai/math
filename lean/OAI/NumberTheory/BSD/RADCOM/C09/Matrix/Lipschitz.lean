module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.MatrixLaw
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Lipschitz estimates on center and spread volumes

Consequences of the monotonicity and ordered secant bounds of
`Sky.CenterLaw`. For any two arguments we only need to pay the budget
at the endpoint of higher volume. For spread volume we use the exact
repeat law — no need to analyze singular loci or differentiate
the formula with inverses.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Sky

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.CenterLaw]
variable {ι : Type} [Finite ι]

lemma center_sub_le_norm (B : Edges ι Packet) (D D' : HMat ι) :
    S.center B D' - S.center B D ≤
      Real.exp 1 * a * Nat.card ι * budget (widths a D') * ‖D' - D‖ := by
  have h₁ : D' - ‖D' - D‖ • (1 : HMat ι) ≤ D :=
    sub_le_iff_le_add.mpr (D'.le_add_norm D)
  have h₂ : D' - ‖D' - D‖ • (1 : HMat ι) ≤ D' :=
    sub_le_self _ (smul_nonneg (norm_nonneg _) zero_le_one)
  apply (sub_le_sub_left (S.center_mono B h₁) _).trans
  apply (S.center_sub_le B h₂).trans
  rw [sub_sub_cancel, HMat.tr_smul, HMat.tr_one]
  exact le_of_eq (by ring)

open scoped Topology

lemma locallyLipschitz_center (B : Edges ι Packet) :
    LocallyLipschitz (S.center B) := by
  intro D
  let f (X : HMat ι) := Real.exp 1 * a * Nat.card ι * budget (widths a X)
  have hc : Continuous f := continuous_const.mul
    (continuous_budget.comp <| continuous_pi fun i =>
      continuous_const.mul (HMat.continuous_diagonal i))
  obtain ⟨K, hK⟩ := exists_gt (f D)
  have h0 : 0 ≤ f D := mul_nonneg (by positivity) (budget_pos _).le
  let A := {X | f X < K}
  have hA : A ∈ 𝓝 D := hc.continuousAt (gt_mem_nhds hK)
  have h (X Y : HMat ι) (hX : X ∈ A) : S.center B X - S.center B Y ≤ K * dist X Y :=
    (S.center_sub_le_norm B Y X).trans (by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (le_of_lt hX) (norm_nonneg _))
  refine ⟨⟨K, h0.trans hK.le⟩, A, hA, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro X hX Y hY
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h _ _ hX, by rw [dist_comm]; exact h _ _ hY⟩

end Sky

namespace Sky

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.MatrixLaw]
variable {J K : Type} [Finite J] [Finite K]

lemma locallyLipschitz_spreadVol (B : Edges K Packet) :
    LocallyLipschitz (S.spreadVol (J := J) B) := by
  let f : J × Fin a → J := Prod.fst
  let L := HMat.selectL (Sum.map f (id : K → K))
  let c : ℝ := (a.factorial : ℝ) ^ Nat.card J
  let scale := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have e : S.spreadVol (J := J) B = scale ∘ (S.center (Edges.block 0 B 0) ∘ L) := by
    ext D
    change _ = c⁻¹ * S.center _ (D.select (Sum.map f id))
    rw [S.center_repeat B D f (by simp [f])]
    exact (inv_mul_cancel_left₀ (show c ≠ 0 by unfold c; positivity) _).symm
  rw [e]
  exact scale.lipschitzWith.locallyLipschitz.comp
    ((S.locallyLipschitz_center _).comp L.lipschitzWith.locallyLipschitz)

end Sky

end OAI.NumberTheory.BSD.RADCOM.C09
