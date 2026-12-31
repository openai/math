module

public import OAI.Analysis.Langlands.PSquare.SquareHilbert
public import OAI.Analysis.Langlands.Square.SquareRat
import OAI.NumberTheory.Langlands.PTensor.Hilbert

/-!
# Sums and differences of squares with price controlled by projective norm

Even a *formal* rational tensor in a positive semidefinite space has a
decomposition controlled in terms of the norm of its image in the completed
real symmetric square (`Square.exists_twice_rat`). For use in Paper 2
(pairing:billing) and Paper 3 (att:null), e.g. on the formal span of a finite
list of marks with a height seminorm. We also give the ordinary real version
(`Square.exists_twice`).
-/

public section

namespace OAI.Analysis.Langlands

namespace Square

open NumberTheory.Langlands

open scoped PTensor RealInnerProductSpace Topology
open Filter

private theorem balance {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * b < c) :
    ∃ p q : ℚ, 8 * p * q = 1 ∧
      2 * (2 * ((‖p‖ * a) ^ 2 + (‖q‖ * b) ^ 2)) < c := by
  have he : ∀ᶠ x in 𝓝 0, (a + x) * (b + x) < c :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨x, hx, hc⟩ := ((frequently_gt_nhds _).and_eventually he).exists
  let u := a + x
  let v := b + x
  have hu : 0 < u := add_pos_of_nonneg_of_pos ha hx
  have hv : 0 < v := add_pos_of_nonneg_of_pos hb hx
  let t : ℝ := √(v / (8 * u))
  have ht : 0 < t := by unfold t; positivity
  let g : ℝ → ℝ := fun z => 2 * (2 * ((‖z‖ * u) ^ 2 + (‖(8 * z)⁻¹‖ * v) ^ 2))
  have heq : g t = u * v := by
    dsimp only [g]
    rw [Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (by positivity : 0 ≤ (8 * t)⁻¹)]
    simp only [t, mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ v / (8 * u))]
    field_simp
    ring
  have he' : ∀ᶠ z in 𝓝 t, g z < c :=
    ContinuousAt.eventually_lt (by dsimp [g]; fun_prop (disch := positivity)) continuousAt_const
      (heq.trans_lt hc)
  obtain ⟨_, ⟨hp, hp'⟩, p, rfl⟩ :=
    mem_closure_iff_nhds.mp (Rat.denseRange_cast t) _ (he'.and (eventually_gt_nhds ht))
  have hp0 : 0 < p := by exact_mod_cast hp'
  refine ⟨p, (8 * p)⁻¹, mul_inv_cancel₀ (by positivity), ?_⟩
  have hau : a ≤ u := le_add_of_nonneg_right hx.le
  have hbv : b ≤ v := le_add_of_nonneg_right hx.le
  apply lt_of_le_of_lt _ hp
  rw [← Rat.norm_cast_real p, ← Rat.norm_cast_real ((8 * p)⁻¹)]
  push_cast
  dsimp only [g]
  gcongr

section

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℚ E]
    (par : ∀ x y : E, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2))

include par

private theorem polarize (x y : E) {c : ℝ} (h : ‖x‖ * ‖y‖ < c) :
    ∃ a b, (2 : ℚ) • sq ℚ a + (-2 : ℚ) • sq ℚ b = mul ℚ x y ∧
           2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 < c := by
  obtain ⟨p, q, hpq, hc⟩ := balance (norm_nonneg _) (norm_nonneg _) h
  refine ⟨p • x + q • y, p • x - q • y, ?_, ?_⟩
  · rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, sq_sub_sq, mul_comm ℚ,
      show (p • x + q • y) + (p • x - q • y) = (2 : ℚ) • p • x by rw [two_smul]; abel,
      show (p • x + q • y) - (p • x - q • y) = (2 : ℚ) • q • y by rw [two_smul]; abel]
    simp only [smul_smul, map_smul, LinearMap.smul_apply]
    rw [show 2 * (2 * q * (2 * p)) = 1 by rw [← hpq]; ring, one_smul]
  · rw [← mul_add, par, norm_smul, norm_smul]
    exact hc

private theorem decompose (t : Square ℚ E) {c : ℝ}
    (h : ‖PTensor.ofTensor (incl t)‖ < c) :
    ∃ (n : ℕ) (r : Fin n → ℚ) (v : Fin n → E), (∀ i, r i = 2 ∨ r i = -2) ∧
      ∑ i, r i • sq ℚ (v i) = t ∧ ∑ i, 2 * ‖v i‖ ^ 2 < c := by
  rw [PTensor.norm_ofTensor] at h
  obtain ⟨_, ⟨n, x, y, ht, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (PTensor.costs_nonempty _) h
  have he : ∀ᶠ ε in 𝓝 0, ∑ i, (‖x i‖ * ‖y i‖ + ε) < c :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hc)
  obtain ⟨ε, hε, hc'⟩ := ((frequently_gt_nhds _).and_eventually he).exists
  choose a b hab hp using fun i => polarize par (x i) (y i) (lt_add_of_pos_right _ hε)
  refine ⟨n + n, Fin.append (fun _ => 2) (fun _ => -2), Fin.append a b, ?_, ?_, ?_⟩
  · exact Fin.addCases (fun i => Or.inl (Fin.append_left ..))
      (fun i => Or.inr (Fin.append_right ..))
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib,
      hab]
    rw [← symm_incl t, ← ht, map_sum]
    exact Finset.sum_congr rfl fun _ _ => (symm_tmul ..).symm
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (hp i).le) hc'

end

variable {E H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem ofTensor_norm [SeminormedAddCommGroup E] [NormedSpace ℚ E]
    (f : E →SL[algebraMap ℚ ℝ] H) (hf : Isometry f) (t : Square ℚ E) :
    ‖PTensor.ofTensor (incl t)‖ = ‖mapP_rat ℝ f.toLinearMap.toAddMonoidHom t‖ := by
  rw [← (PTensor.isometry_map_rat hf hf).norm_map_of_map_zero (map_zero _)
        (PTensor.ofTensor (incl t)), ← PSquare.norm_incl]
  congr 1
  induction t using induction_on with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul x y =>
    rw [mapP_rat_mul, PSquare.incl_mul, incl_mul, map_smul, map_add,
        PTensor.ofTensor_tmul, PTensor.ofTensor_tmul, map_smulₛₗ, map_add,
        PTensor.map_tmul, PTensor.map_tmul, map_inv₀, map_ofNat]
    rfl

variable [AddCommGroup E]

/-- A formal rational tensor can be presented as a signed sum of twice-squares
with sum of twice-squared lengths arbitrarily close to its real projective
seminorm. No nondegeneracy required. -/
theorem exists_twice_rat [Module ℚ E] (f : E →+ H) (t : Square ℚ E) {c : ℝ}
    (h : ‖mapP_rat ℝ f t‖ < c) :
    ∃ (n : ℕ) (r : Fin n → ℚ) (v : Fin n → E), (∀ i, r i = 2 ∨ r i = -2) ∧
      ∑ i, r i • sq ℚ (v i) = t ∧ ∑ i, 2 * ‖f (v i)‖ ^ 2 < c := by
  let := NormedSpace.restrictScalars ℚ ℝ H
  let f' : E →ₗ[ℚ] H := { f with map_smul' := map_rat_smul f }
  let := SeminormedAddCommGroup.induced E H f'
  let := NormedSpace.induced ℚ E H f'
  have hf : Isometry f := AddMonoidHomClass.isometry_of_norm _ fun _ => rfl
  let g : E →SL[algebraMap ℚ ℝ] H := {
    f with
    map_smul' := fun r x => (map_rat_smul f r x).trans (algebraMap_smul ℝ _ _).symm
    cont := hf.continuous }
  refine decompose (fun x y => ?_) t ((ofTensor_norm g hf t).trans_lt h)
  change ‖f (x + y)‖ ^ 2 + ‖f (x - y)‖ ^ 2 = 2 * (‖f x‖ ^ 2 + ‖f y‖ ^ 2)
  rw [map_add, map_sub, parallelogram_law_with_norm ℝ]

theorem mapP_map_rat {F : Type*} [AddCommGroup F] [Module ℚ F]
    [Module ℝ E] (f : E →ₗ[ℝ] H) (g : F →+ E) (t : Square ℚ F) :
    mapP f (map_rat g t) = mapP_rat ℝ (f.toAddMonoidHom.comp g) t := by
  induction t using induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | mul _ _ =>
    rw [map_rat_mul, mapP_mul, mapP_rat_mul]
    rfl

theorem exists_twice [Module ℝ E] (f : E →ₗ[ℝ] H) (t : Square ℝ E) {c : ℝ}
    (h : ‖mapP f t‖ < c) :
    ∃ (n : ℕ) (r : Fin n → ℝ) (v : Fin n → E), (∀ i, r i = 2 ∨ r i = -2) ∧
      ∑ i, r i • sq ℝ (v i) = t ∧ ∑ i, 2 * ‖f (v i)‖ ^ 2 < c := by
  let := Module.compHom E (algebraMap ℚ ℝ)
  obtain ⟨s, rfl⟩ := map_rat_surjective (f := .id E) (fun x => ⟨x, rfl⟩) t
  rw [mapP_map_rat] at h
  obtain ⟨n, r, v, hr, rfl, hc⟩ := exists_twice_rat _ s h
  refine ⟨n, fun i => algebraMap ℚ ℝ (r i), v, ?_, ?_, hc⟩
  · intro i
    rcases hr i with e | e <;> simp [e]
  · simp only [map_sum, map_smul, map_rat_sq]; rfl

theorem exists_decomp_rat [Module ℚ E] (f : E →+ H) (t : Square ℚ E) {c : ℝ}
    (h : ‖mapP_rat ℝ f t‖ < c) :
    ∃ (n : ℕ) (r : Fin n → ℚ) (v : Fin n → E),
      ∑ i, r i • sq ℚ (v i) = t ∧ ∑ i, ‖r i‖ * ‖f (v i)‖ ^ 2 < c := by
  obtain ⟨n, r, v, hr, ht, hc⟩ := exists_twice_rat f t h
  have hr' (i : Fin n) : ‖r i‖ = 2 := by
    rw [← Rat.norm_cast_real]
    rcases hr i with e | e <;> norm_num [e]
  exact ⟨n, r, v, ht, by simpa only [hr']⟩

theorem exists_decomp [Module ℝ E] (f : E →ₗ[ℝ] H) (t : Square ℝ E) {c : ℝ}
    (h : ‖mapP f t‖ < c) :
    ∃ (n : ℕ) (r : Fin n → ℝ) (v : Fin n → E),
      ∑ i, r i • sq ℝ (v i) = t ∧ ∑ i, ‖r i‖ * ‖f (v i)‖ ^ 2 < c := by
  obtain ⟨n, r, v, hr, ht, hc⟩ := exists_twice f t h
  have hr' (i : Fin n) : ‖r i‖ = 2 := by
    rcases hr i with e | e <;> norm_num [e]
  exact ⟨n, r, v, ht, by simpa only [hr']⟩

end Square

end OAI.Analysis.Langlands
