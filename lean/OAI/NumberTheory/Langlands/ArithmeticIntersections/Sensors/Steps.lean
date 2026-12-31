module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Telescoping the three variance steps

Each step requires an estimate of how output errors at the places of an octave
depend on inputs, with a signed mass difference term and an error with bounded
sum of squares. After averaging to cancel the masses, we bound the sum of eighth
powers of the averaged final squared errors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

/-- Single variance step. `s` places, `m` mass differences to telescope away,
`f` input mismatch, `g` output mismatch. -/
def Step {W : Type*} (s : Finset W) (C : ℝ) (m f g : W → ℝ) : Prop :=
  ∃ d : W → ℝ, ∑ w ∈ s, (d w) ^ 2 ≤ C ∧
    ∀ w ∈ s, 0 ≤ g w ∧ g w ≤ C ∧ g w ^ 2 ≤ d w + C * f w + m w

/-- Three steps (masses indexed from zero). -/
def Steps {W : Type*} (s : Finset W) (C ε : ℝ) (m : Fin 3 → W → ℝ) (g : W → ℝ) : Prop :=
  ∃ f h : W → ℝ, Step s C (m 0) (fun _ => ε) f ∧ Step s C (m 1) f h ∧ Step s C (m 2) h g

variable {W : Type*} {s : Finset W} {C ε : ℝ}

lemma Step.mono {m f g g' : W → ℝ} (h : Step s C m f g)
    (hg : ∀ w ∈ s, 0 ≤ g' w ∧ g' w ≤ g w) : Step s C m f g' := by
  obtain ⟨d, hd, he⟩ := h
  refine ⟨d, hd, fun w hw => ?_⟩
  obtain ⟨hl, hr⟩ := hg w hw
  exact ⟨hl, hr.trans (he w hw).2.1, (pow_le_pow_left₀ hl hr _).trans (he w hw).2.2⟩

lemma Steps.mono {m : Fin 3 → W → ℝ} {g g' : W → ℝ} (h : Steps s C ε m g)
    (hg : ∀ w ∈ s, 0 ≤ g' w ∧ g' w ≤ g w) : Steps s C ε m g' := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := h
  exact ⟨a,b,h₁,h₂,h₃.mono hg⟩

open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma sq_mean_le (f : ι → ℝ) : (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  let m := 𝔼 i, f i
  have h : 𝔼 i, (2 * m * f i - m^2) ≤ 𝔼 i, (f i)^2 :=
    expect_le_expect fun i _ => by nlinarith [sq_nonneg (f i - m)]
  simp only [expect_sub_distrib, ←mul_expect, expect_const, univ_nonempty] at h
  unfold m at h; linarith

private lemma raise {D F x d f : ℝ} (k : ℕ) (hk : 0 < k)
    (hd : d^2 ≤ D) (hf : f^2 ≤ F) (hx : 0 ≤ x) (hx' : x ≤ C^2)
    (h : x ≤ d + C*f + ε) :
    x^(2*k) ≤ (C^4)^(k-1)*6*(D+ε^2) + (6*C^2)^k * F^k := by
  have h₂ : x^2 ≤ 3 * (D+ε^2) + 3*C^2*F := by
    apply (pow_le_pow_left₀ hx h _).trans
    nlinarith [sq_nonneg (d-C*f), sq_nonneg (d-ε), sq_nonneg (C*f-ε),
      mul_le_mul_of_nonneg_left hf (sq_nonneg C)]
  have hD := (sq_nonneg _).trans hd
  have hF := (sq_nonneg _).trans hf
  rw [pow_mul]
  rcases le_total (D+ε^2) (C^2*F) with h|h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ, mul_assoc _ 6, Nat.succ_sub_one]
    have hbound : x^2 ≤ C^4 := by
      rw [show 4=2*2 from rfl, pow_mul]
      exact pow_le_pow_left₀ hx hx' _
    gcongr
    linarith

def bound (C : ℝ) (k : ℕ) (B : ℝ) : ℝ :=
  (C^4)^(k-1)*6*(C+1) + (6*C^2)^k * B

lemma step_bound {m f g : ι → W → ℝ} (h : ∀ i, Step s C (m i) (f i) (g i))
    (hm : ∀ w ∈ s, 𝔼 i, m i w ≤ ε) (he : s.card * ε^2 ≤ (1 : ℝ))
    {k : ℕ} (hk : 0 < k) {B : ℝ} (hf : ∑ w ∈ s, (𝔼 i, (f i w)^2)^k ≤ B) :
    ∑ w ∈ s, (𝔼 i, (g i w)^2)^(2*k) ≤ bound C k B := by
  choose d hd hg using h
  have q w (hw : w ∈ s) : (𝔼 i, (g i w)^2)^(2*k) ≤
      (C^4)^(k-1)*6*((𝔼 i, (d i w)^2) + ε^2) + (6*C^2)^k * (𝔼 i, (f i w)^2)^k := by
    apply raise k hk (sq_mean_le _) (sq_mean_le _) (expect_nonneg fun _ _ => sq_nonneg _)
    · apply expect_le univ_nonempty
      intro i _
      exact pow_le_pow_left₀ (hg i w hw).1 (hg i w hw).2.1 _
    · refine le_trans (expect_le_expect fun i _ => (hg i w hw).2.2) ?_
      simp only [expect_add_distrib, ←mul_expect]
      gcongr
      exact hm w hw
  refine (sum_le_sum q).trans ?_
  rw [sum_add_distrib, ←mul_sum, ←mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
    ←expect_sum_comm]
  unfold bound
  gcongr
  exact expect_le univ_nonempty fun i _ => hd i

def stepsBound (C : ℝ) : ℝ := bound C 4 (bound C 2 (bound C 1 1))

lemma steps_bound {m : ι → Fin 3 → W → ℝ} {g : ι → W → ℝ}
    (h : ∀ i, Steps s C ε (m i) (g i))
    (hm : ∀ k w, w ∈ s → 𝔼 i, m i k w ≤ ε) (he : s.card * ε^2 ≤ (1 : ℝ)) :
    ∑ w ∈ s, (𝔼 i, (g i w)^2)^8 ≤ stepsBound C := by
  choose a b h₁ h₂ h₃ using h
  refine step_bound h₃ (hm _) he (k := 4) (by decide) ?_
  refine step_bound h₂ (hm _) he (k := 2) (by decide) ?_
  refine step_bound h₁ (hm _) he (k := 1) (by decide) ?_
  simpa using he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
