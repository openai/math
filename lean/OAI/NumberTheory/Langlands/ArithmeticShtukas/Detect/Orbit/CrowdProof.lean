module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Crowd

/-!
# Failure of asymptotic pin equality gives exchangeable crowds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit

open Equiv Filter Topology
open scoped BigOperators

variable {E O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (S : Screen E O)

-- An averaged reading.
private def voice {n : ℕ} (i : Fin n) : Reading E O :=
  ((caucus i).card:ℝ)⁻¹ • ∑ σ ∈ caucus i, S.pin (national n σ)

private lemma voice_eval {n : ℕ} (i : Fin n) (w X) :
    voice S i w X = vote (fun σ => S.pin σ w X) i := by
  simp [voice, vote, LinearMap.sum_apply, Finset.expect_eq_sum_div_card, div_eq_inv_mul]

private lemma voice_mem {n : ℕ} (i : Fin n) : voice S i ∈ S.span :=
  Submodule.smul_mem _ _
    (Submodule.sum_mem _ (fun _ _ => Submodule.subset_span (Set.mem_range_self _)))

private lemma voice_rot {n : ℕ} (i : Fin n) (τ : Perm (Fin n)) (w X) :
    voice S (τ i) w (S.perm (national n τ) X) = voice S i w X := by
  rw [voice_eval, voice_eval]
  exact vote_twist _ _ (fun σ => S.mul _ _ _ _)

private lemma spread :
    ∃ C > 0, ∀ {n} (i j : Fin n) w X,
      |voice S i w X - voice S j w X| ≤ C * ‖w‖ * S.m X := by
  obtain ⟨C, c, h⟩ := S.bound
  refine ⟨C+C, add_pos c c, ?_⟩
  intro n i j w X
  have b (i : Fin n) : |voice S i w X| ≤ C * ‖w‖ * S.m X := by
    rw [voice_eval]
    refine (Finset.abs_expect_le ..).trans (Finset.expect_le (caucus_nonempty _) (fun σ _ => ?_))
    exact (h w (S.perm _ X)).trans_eq (by rw [S.m_perm])
  rw [add_mul, add_mul]
  exact (abs_sub ..).trans (add_le_add (b i) (b j))

private lemma sizes {B} (b : 0 ≤ B) (f : O → ℝ)
    (bound : ∀ X, |f X| ≤ B * S.m X) (Y) (loud : S.m Y < f Y) :
    S.size f ∈ Set.Icc 1 B := by
  let T := {c : ℝ | 0 ≤ c ∧ ∀ X, |f X| ≤ c * S.m X}
  have m : B ∈ T := ⟨b, bound⟩
  refine ⟨le_csInf ⟨B, m⟩ ?_, csInf_le ⟨0, fun _ h => h.1⟩ m⟩
  intro c h
  by_contra! q
  apply loud.not_ge
  exact (le_abs_self _).trans ((h.2 Y).trans
    ((mul_le_mul_of_nonneg_right q.le (S.nonneg _)).trans_eq (one_mul _)))

private lemma turns {n : ℕ} (i j a b : Fin n) (h : i ≠ j) (k : a ≠ b) :
    ∃ τ : Perm (Fin n), τ i = a ∧ τ j = b := by
  refine ⟨swap (swap i a j) b * swap i a, ?_, swap_apply_left ..⟩
  have d : a ≠ swap i a j := by simpa using (swap i a).injective.ne h
  simp [swap_apply_of_ne_of_ne d k]

theorem crowdLaw : CrowdLaw := by
  intro E O _ _ S w fail
  obtain ⟨C, c, b⟩ := spread S
  unfold Blurs at fail
  push Not at fail
  obtain ⟨ε, e, often⟩ := fail
  refine ⟨{u | ‖u‖ < ‖w‖ + 1 ∧ C * ‖w - u‖ < ε / 2}, ?_, fun W sub => ?_⟩
  · apply (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul (continuous_const.sub continuous_id).norm)
        continuous_const) |>.mem_nhds
    exact ⟨lt_add_of_pos_right ‖w‖ one_pos, by simpa using half_pos e⟩
  let r := (ε / 2)⁻¹
  have rp : 0 < r := inv_pos.mpr (half_pos e)
  refine ⟨r * (C * (‖w‖ + 1)), fun J _ _ => ?_⟩
  obtain ⟨n, ⟨i, j, Y, l⟩, d⟩ := (often.and_eventually (eventually_ge_atTop (Fintype.card J))).exists
  erw [← voice_eval, ← voice_eval] at l
  have hij : i ≠ j := by
    rintro rfl
    rw [sub_self] at l
    exact not_lt_of_ge (mul_nonneg e.le (S.nonneg _)) l
  obtain ⟨f⟩ : Nonempty (J ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨fun k => r • voice S (f k), fun _ => Submodule.smul_mem _ _ (voice_mem S _), ?_, ?_⟩
  · intro u mu p q pq
    obtain ⟨nu, delta⟩ := sub mu
    obtain ⟨τ, h, k⟩ := turns i j (f p) (f q) hij (f.injective.ne pq)
    apply sizes S (by positivity) _ _ (S.perm (national n τ) Y)
    · simp only [← mul_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← h, ← k, voice_rot, S.m_perm]
      rw [show r = (ε / 2)⁻¹ from rfl, lt_inv_mul_iff₀ (half_pos e)]
      have small := ((le_abs_self _).trans (b i j (w - u) Y)).trans
        (mul_le_mul_of_nonneg_right delta.le (S.nonneg Y))
      rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply] at small
      linarith
    · intro X
      simp only [← mul_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [abs_mul, abs_of_pos rp, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ rp.le
      exact (b ..).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left nu.le c.le) (S.nonneg _))
  · intro σ
    refine ⟨national n (σ.viaEmbedding f), fun p u X => ?_⟩
    dsimp only
    rw [← Perm.viaEmbedding_apply σ f p]
    exact congrArg (r * ·) (voice_rot ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit
