module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Tape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

namespace Move

open Metric Module
set_option autoImplicit false
set_option maxHeartbeats 40000

private theorem adjust {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v : V) (h : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • v‖ = 1 :=
  ⟨(‖v‖:ℂ)⁻¹, by simp [h], by simp [norm_smul, h]⟩

private theorem unit_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {I : Type*} [Fintype I] (e : Basis I ℂ V) :
    ∃ b : Basis I ℂ V, (∀ i, ‖b i‖ ≤ 1) ∧
      ∀ i (v : V), ‖v‖ ≤ 1 → ‖b.coord i v‖ ≤ 1 := by
  classical
  have hc : Continuous e.det := by
    change Continuous fun v => (e.toMatrix v).det
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  have := FiniteDimensional.proper ℂ V
  obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    (nonempty_closedBall.mpr (show 0 ≤ (1:ℝ) from zero_le_one)) hc.norm.continuousOn
    (s := closedBall (0 : I → V) 1)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hv
  have maxdet (w : I → V) (hw : ∀ i, ‖w i‖ ≤ 1) : ‖e.det w‖ ≤ ‖e.det v‖ :=
    hmax (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hw))
  have hp : 0 < ‖e.det v‖ := by
    choose c hc hu using fun i => adjust (e i) (e.ne_zero i)
    apply lt_of_lt_of_le _ (maxdet (fun i => c i • e i) (fun i => (hu i).le))
    rw [e.det.map_smul_univ, e.det_self, smul_eq_mul, mul_one]
    exact norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hc i)
  obtain ⟨li, sp⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hp))
  refine ⟨Basis.mk li sp.ge, by simpa using hv, fun i w hw => ?_⟩
  apply (mul_le_mul_iff_of_pos_left hp).mp
  rw [mul_one, ← norm_smul, ← LinearMap.smul_apply, e.det_smul_mk_coord_eq_det_update]
  refine maxdet (Function.update v i w) (fun j => ?_)
  by_cases h : j = i <;> simp [h, hv, hw]

/-- Auerbach coordinates for sup norm. -/
theorem auerbach (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] :
    ∃ f : (Fin (finrank ℂ V) → ℂ) ≃ₗ[ℂ] V, ∀ a,
      ‖a‖ ≤ ‖f a‖ ∧ ‖f a‖ ≤ finrank ℂ V * ‖a‖ := by
  obtain ⟨b, hv, hc⟩ := unit_basis (finBasis ℂ V)
  refine ⟨b.equivFun.symm, fun a => ⟨?_, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := b.equivFun.surjective a
    rw [LinearEquiv.symm_apply_apply]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr (fun i => ?_)
    change ‖b.coord i v‖ ≤ ‖v‖
    by_cases h : v = 0
    · simp [h]
    obtain ⟨c, hc0, e⟩ := adjust v h
    apply (mul_le_mul_iff_of_pos_left (norm_pos_iff.mpr hc0)).mp
    rw [← norm_smul, ← map_smul, ← norm_smul, e]
    exact hc i _ e.le
  · rw [Basis.equivFun_symm_apply]
    simpa using (norm_sum_le Finset.univ _).trans
      (Finset.sum_le_sum (g := fun _ => ‖a‖) (fun i _ =>
        show ‖a i • b i‖ ≤ ‖a‖ from by
          rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hv i)).trans (norm_le_pi_norm a i)))

open Common

variable {n : ℕ}

private theorem sub_basis (U : Submodule ℂ (V ℂ n)) :
    ∃ f : (Fin (finrank ℂ U) → ℂ) ≃ₗ[ℂ] U, ∀ a,
      ‖a‖ ≤ loud (f a).1 ∧ loud (f a).1 ≤ finrank ℂ U * ‖a‖ := by
  let N : AddGroupNorm (V ℂ n) :=
    ⟨⟨loud, loud_zero, loud_add_le, loud_neg⟩,
     fun _ e => by_contra fun h => (loud_pos.mpr h).ne' e⟩
  let := N.toNormedAddCommGroup
  let : NormedSpace ℂ (V ℂ n) := ⟨fun a v => (loud_smul a v).le⟩
  exact auerbach U

/-- Auerbach coordinates for sections satisfying the order conditions. -/
structure Seats (M : Dyad) (a J : ℕ) (W : Set (Cell M.m)) where
  dim : ℕ
  small : dim ≤ 2 * (M.m^2 * a)
  large : 2 * (M.m^2 * a) ≤ dim + Nat.card W * J
  inMap : (Fin dim → ℂ) →ₗ[ℂ] Work M ℂ a
  order (v) (i : Cell M.m) : i ∈ W → (J:ℕ∞) ≤ (inMap v).order (center 0 i)
  basis (v) : ‖v‖ ≤ loud (inMap v) ∧ loud (inMap v) ≤ dim * ‖v‖

theorem seats (M : Dyad) (a J : ℕ) (W : Set (Cell M.m)) (ha : 0 < a) :
    Nonempty (Seats M a J W) := by
  classical
  let p (i : W) : (E ℂ).space.Param (center 0 i.1) := Classical.ofNonempty
  let je := LineBundle.jets (L := L ℂ ^ (M.m^2 * a)) (fun _ => J) p
    (fun _ => Classical.ofNonempty)
  have := M.m_pos
  have hdim := finrank_V ℂ (show 0 < M.m^2 * a by positivity)
  obtain ⟨f, hf⟩ := sub_basis (LinearMap.ker je)
  refine ⟨_, (Submodule.finrank_le (LinearMap.ker je)).trans hdim.le, ?_,
    (LinearMap.ker je).subtype ∘ₗ f.toLinearMap,
    fun v i hi => ?_, hf⟩
  · rw [← hdim, ← je.finrank_range_add_finrank_ker, add_comm]
    gcongr
    apply (Submodule.finrank_le _).trans
    simp [Fintype.card_sigma, Nat.card_eq_fintype_card]
  · have he : je (f v).1 = 0 := (f v).2
    exact (LineBundle.jets_eq_zero _ _ _ _).mp he ⟨i, hi⟩

end Move
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
