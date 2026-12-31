module

public import OAI.NumberTheory.Langlands.SeedTransport
public import OAI.NumberTheory.Langlands.Separation.Normal

/-!
# Scalar seed with uniform score law

Strengthened version resulting from `mixed:seed-prop` + `mixed:equalize`.
Contexts are those of P1 Measurements. Natural scores and costs suffice.
Coordinates with P4's use; transport by exact scaling functors to adjust length.

Uniformity: constants and threshold simultaneous over a whole class satisfying
`UniformNormal`, in particular (by its `NormalAPI`) over separating categories.
As usual, universe parameter fixed before choosing constants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed

open Filter Real Separation

def Sparse {Γ : Type} [Fintype Γ] (c : Γ → ℕ) : Prop :=
  (∀ g, 0 < c g) ∧ ∑ g, exp (-2 * c g) ≤ 1 / 2

structure Good {C : Ac} [Abel C] [Measured C] [QLinear C]
    {P : C} {m : ℕ} {I Γ : Type} [Finite I] (c : Γ → ℕ)
    (w : Γ → Matrix I I ℚ) (F : NFlag m (Sb (copies I P))) : Prop where
  pos : 0 < len C P
  law : ∀ j ≤ m, rk (F.ge j) - rk (F.ge (j+1)) = len C (copies I P) / (m+1)
  rms : m / (100 : ℝ) ≤ F.switchRms
  loss : ∀ g, F.MatLoss (w g) (c g)

def Supports (C : Ac) [Abel C] [Measured C] [QLinear C] (D m : ℕ) : Prop :=
  ∀ (I : Type) [Finite I], Nat.card I = D →
    ∀ (Γ : Type) [Fintype Γ] (c : Γ → ℕ), Sparse c →
    ∀ w : Γ → Matrix I I ℚ, ∃ (P : C) (F : NFlag m (Sb (copies I P))), Good c w F

def UniformSeed (H : ClassPred) : Prop :=
  ∃ b > 0, ∀ᶠ D : ℕ in atTop,
    ∀ m : ℕ, 0 < m → m ≤ b * √(log D) →
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      H C → Supports C D m

universe u
class Results : Prop where
  seed {H : ClassPred.{u}} : UniformNormal H → UniformSeed H

variable {C D : Ac} [Abel C] [Measured C] [QLinear C]
    [Abel D] [Measured D] [QLinear D]
    {P : C} {m : ℕ} {I Γ : Type} [Finite I] {c : Γ → ℕ}
    {w : Γ → Matrix I I ℚ} {F : NFlag m (Sb (copies I P))}

/-- Length adjustment. -/
theorem Good.array (good : Good c w F)
    {A : AF C D} {r : ℝ} (h : A.Scales r) (hr : 0 < r) :
    Good c w (F.array A) where
  pos := by rw [h.len_mul]; exact mul_pos hr good.pos
  law j hj := by
    have hh i : rk ((F.array A).ge i) = r * rk (F.ge i) := by
      simpa [NFlag.mass, Sb.rk_bot] using F.pairScale_array F h i i
    have hh0 : len D (copies I (A P)) = r * len C (copies I P) := by
      simpa using hh 0
    rw [hh, hh, ← mul_sub, good.law j hj, hh0, mul_div_assoc]
  rms := by rw [F.switchRms_array h hr]; exact good.rms
  loss g := (good.loss g).array A

theorem sparse_floor {Γ : Type} [Fintype Γ] {a : Γ → ℝ} (ha : ∀ g, 1 ≤ a g)
    (h : ∑ g, exp (-a g) < 1 / 2) : Sparse fun g => ⌊a g⌋₊ := by
  have pos g : 0 < ⌊a g⌋₊ := Nat.floor_pos.mpr (ha g)
  refine ⟨pos, le_trans (Finset.sum_le_sum fun g _ => exp_le_exp.mpr ?_) h.le⟩
  have : 1 ≤ (⌊a g⌋₊ : ℝ) := by exact_mod_cast pos g
  linarith [Nat.lt_floor_add_one (a g)]

omit [Measured C] in
theorem real_loss {a : ℝ} (ha : 1 ≤ a) {M : Matrix I I ℚ} (loss : F.MatLoss M ⌊a⌋₊)
    (s : ℝ) :
    (bipro.scalar P M).Sends (F.ge ⌈s⌉₊) (F.ge ⌈s-a⌉₊) := by
  by_cases hs : s ≤ a
  · rw [Nat.ceil_eq_zero.mpr (sub_nonpos.mpr hs), F.at_zero, Mor.sends_iff_push]
    exact le_top
  have hsa : 0 ≤ s - a := sub_nonneg.mpr (le_of_not_ge hs)
  refine Mor.sends_iff_pull.mpr (le_trans (F.anti ?_) (loss ⌈s-a⌉₊))
  rw [← Nat.ceil_add_natCast hsa]
  apply Nat.ceil_mono
  linarith [Nat.floor_le (show 0 ≤ a by linarith)]

/-- Version matching the manuscript's real radius and costs. Scores natural in
`[0,R]`; `F.ge ⌈s⌉₊` is the cut at scores `≥ s`. `η = 1/200`. -/
theorem Supports.manuscript {R : ℝ} (hR : 1 ≤ R)
    (h : Supports C (Nat.card I) ⌊R⌋₊)
    [Fintype Γ] {a : Γ → ℝ} (ha : ∀ g, 1 ≤ a g)
    (ha' : ∑ g, exp (-a g) < 1 / 2)
    (w : Γ → Matrix I I ℚ) :
    ∃ (P : C) (F : NFlag ⌊R⌋₊ (Sb (copies I P))),
      0 < len C P ∧ R/200 ≤ F.switchRms ∧
      ∀ g (s : ℝ), (bipro.scalar P (w g)).Sends (F.ge ⌈s⌉₊) (F.ge ⌈s-a g⌉₊) := by
  obtain ⟨P,F,good⟩ := h I rfl Γ _ (sparse_floor ha ha') w
  refine ⟨P,F,good.pos, le_trans ?_ good.rms, fun g => real_loss (ha g) (good.loss g)⟩
  have : 1 ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hR
  linarith [Nat.lt_floor_add_one R]

/-- Scalar seed proposition at real radius, with constant 1/200. -/
theorem UniformSeed.manuscript {H : ClassPred} (h : UniformSeed H) :
    ∃ b > 0, ∀ᶠ D : ℕ in atTop,
      let R := b * √(log D)
      ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C], H C →
        ∀ (I : Type) [Finite I], Nat.card I = D →
          ∀ (Γ : Type) [Fintype Γ] (a : Γ → ℝ), (∀ g, 1 ≤ a g) →
            ∑ g, exp (-a g) < 1 / 2 →
            ∀ w : Γ → Matrix I I ℚ,
            ∃ (P : C) (F : NFlag ⌊R⌋₊ (Sb (copies I P))),
              0 < len C P ∧ R/200 ≤ F.switchRms ∧
              ∀ g (s : ℝ), (bipro.scalar P (w g)).Sends (F.ge ⌈s⌉₊) (F.ge ⌈s-a g⌉₊) := by
  obtain ⟨b,bp,hb⟩ := h
  have t : Tendsto (fun D : ℕ => b * √(log D)) atTop atTop :=
    ((tendsto_sqrt_atTop.comp tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop bp
  refine ⟨b,bp, ?_⟩
  filter_upwards [hb, t.eventually (eventually_ge_atTop 1)] with D hD hr
  intro R C _ _ _ _ hc I _ hI Γ _ a ha hs w
  have hR : 1 ≤ R := hr
  have sp := hD ⌊R⌋₊ (Nat.floor_pos.mpr hR) (Nat.floor_le (by linarith)) C hc
  rw [← hI] at sp
  exact sp.manuscript hR ha hs w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed
