module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Data
public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.LitBasic
import OAI.NumberTheory.Langlands.Price.Rank

/-!
# The quantitative lighting estimate
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

variable {C : TriCat.{0}}

/-- Mesh read on a narrow input. -/
@[expose] def Reads (H : Projector C) (P : Price C) (f : C → ℂ) (r : ℝ) : Prop :=
  ∀ p X, P.Ioc (p-0.066) (p+0.066) X → ‖f X‖ ≤ r * (H.R 0).mass (H.J.obj X)

theorem light (s : Shine) :
  ∀ d K bgt r, 0 ≤ r → ∀ c : ℝ, ∃ M, 0 < M ∧
    ∀ {C : TriCat.{0}} (P : ℝ → Price C) (f : C → ℂ) (g : ℕ) (a : Bow C) (w : ℝ),
      ContinuousOn P (Set.Ici 1) →
      (∀ (j : ℕ), 0 < j → ∀ u : ℚ, 1 ≤ u → c * j^g ≤ (u:ℝ) →
        ∃ (H : Projector C) (δ : ℝ),
          δ * j ≤ 1/128 ∧ H.Ready (P u) a d K bgt w δ ∧ Reads H (P u) f r) →
      Lit P g a w f 0.435 M := by
  intro d K b r hr c
  obtain ⟨M,m,S⟩ := s d K b
  refine ⟨max 1 (max c (r*M)), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro C P f g a w hp proj
  refine lit_of_rat (s := 0.4345) (s' := 0.435) hp ?_ (by norm_num)
  intro j hj u hu h p X x
  obtain ⟨H,δ,t,ready,read⟩ := proj j hj u (by exact_mod_cast hu) ((mul_le_mul_of_nonneg_right
    ((le_max_left ..).trans (le_max_right ..)) (by positivity)).trans h)
  apply (read (p+1/2) X ⟨x.1 (by linarith), (P u).low_mono x.2 (by linarith)⟩).trans
  apply (mul_le_mul_of_nonneg_left (S _ _ _ ready j hj t p X
    ⟨fun _ _ => x.1 (by linarith), (P u).low_mono x.2 (by linarith)⟩) hr).trans
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..))
      (pow_nonneg ready.weight.le _)) ((P u).rk_nonneg ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
