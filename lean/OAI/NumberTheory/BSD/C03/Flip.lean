module

public import OAI.NumberTheory.HeckeWeil.AR.WithTop

/-!
# Negation bridge

Connect positive-height (`WithTop`) conventions to signed degrees
(`WithBot`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

/-- Negate, exchanging top for bottom. -/
def negTop (a : WithTop ℝ) : WithBot ℝ :=
  a.recTopCoe ⊥ (fun x => ↑(-x))

/-- Negate, exchanging bottom for top. -/
def negBot (b : WithBot ℝ) : WithTop ℝ :=
  b.recBotCoe ⊤ (fun x => ↑(-x))

@[simp] theorem negTop_top : negTop ⊤ = ⊥ := rfl
@[simp] theorem negBot_bot : negBot ⊥ = ⊤ := rfl
@[simp] theorem negTop_coe (x : ℝ) : negTop x = ↑(-x) := rfl
@[simp] theorem negBot_coe (x : ℝ) : negBot x = ↑(-x) := rfl

variable {a a' : WithTop ℝ} {b b' : WithBot ℝ}

@[simp] theorem negBot_negTop (a : WithTop ℝ) : negBot (negTop a) = a := by
  cases a <;> simp

@[simp] theorem negTop_negBot (b : WithBot ℝ) : negTop (negBot b) = b := by
  cases b <;> simp only [negBot_bot, negTop_top, negBot_coe, negTop_coe, neg_neg]

@[simp] theorem negTop_le_negTop : negTop a ≤ negTop a' ↔ a' ≤ a := by
  cases a <;> cases a' <;> simp

@[simp] theorem negBot_le_negBot : negBot b ≤ negBot b' ↔ b' ≤ b := by
  rw [← negTop_le_negTop, negTop_negBot, negTop_negBot]

theorem negTop_le : negTop a ≤ b ↔ negBot b ≤ a := by
  rw [← negBot_le_negBot, negBot_negTop]

theorem negBot_le : negBot b ≤ a ↔ negTop a ≤ b :=
  negTop_le.symm

theorem le_negTop : b ≤ negTop a ↔ a ≤ negBot b := by
  rw [← negBot_le_negBot, negBot_negTop]

theorem le_negBot : a ≤ negBot b ↔ b ≤ negTop a :=
  le_negTop.symm

theorem negTop_injective : Function.Injective negTop := Function.LeftInverse.injective negBot_negTop
theorem negBot_injective : Function.Injective negBot := Function.LeftInverse.injective negTop_negBot

@[simp] theorem negTop_eq_bot : negTop a = ⊥ ↔ a = ⊤ := by
  rw [← negTop_top, negTop_injective.eq_iff]

@[simp] theorem negBot_eq_top : negBot b = ⊤ ↔ b = ⊥ := by
  rw [← negBot_bot, negBot_injective.eq_iff]

@[simp] theorem negTop_zero : negTop 0 = 0 := by rw [← WithTop.coe_zero, negTop_coe, neg_zero]; rfl
@[simp] theorem negBot_zero : negBot 0 = 0 := by rw [← WithBot.coe_zero, negBot_coe, neg_zero]; rfl

@[simp] theorem negTop_nonpos : negTop a ≤ 0 ↔ 0 ≤ a := by rw [negTop_le, negBot_zero]
@[simp] theorem negBot_nonneg : 0 ≤ negBot b ↔ b ≤ 0 := by rw [le_negBot, negTop_zero]

theorem negTop_add (a a' : WithTop ℝ) : negTop (a + a') = negTop a + negTop a' := by
  cases a with
  | top => simp
  | coe x =>
    cases a' with
    | top => simp
    | coe y =>
      rw [← WithTop.coe_add, negTop_coe, negTop_coe, negTop_coe, ← WithBot.coe_add, neg_add]

theorem negBot_add (b b' : WithBot ℝ) : negBot (b + b') = negBot b + negBot b' := by
  apply negTop_injective
  rw [negTop_negBot, negTop_add, negTop_negBot, negTop_negBot]

def negTopIso : WithTop ℝ ≃o (WithBot ℝ)ᵒᵈ where
  toFun := negTop
  invFun := negBot
  left_inv := negBot_negTop
  right_inv := negTop_negBot
  map_rel_iff' := negTop_le_negTop

theorem continuous_negTop : Continuous negTop := negTopIso.continuous
theorem continuous_negBot : Continuous negBot := negTopIso.symm.continuous

theorem negTop_coe_mul (x : ℝ) (a : WithTop ℝ) : negTop (x * a) = x * negTop a := by
  cases a with
  | top =>
    rcases eq_or_ne x 0 with rfl | h
    · simp
    rw [WithTop.mul_top, negTop_top, WithBot.mul_bot]
    · simpa
    · simpa
  | coe y =>
    rw [← WithTop.coe_mul, negTop_coe, negTop_coe, ← WithBot.coe_mul, mul_neg]

theorem negBot_coe_mul (x : ℝ) (b : WithBot ℝ) : negBot (x * b) = x * negBot b := by
  apply negTop_injective
  rw [negTop_negBot, negTop_coe_mul, negTop_negBot]

theorem negTop_usc {X : Type*} [TopologicalSpace X] {f : X → WithTop ℝ}
    (hf : LowerSemicontinuous f) :
    UpperSemicontinuous fun x => negTop (f x) :=
  continuous_negTop.comp_lowerSemicontinuous_antitone hf (fun _ _ h => negTop_le_negTop.mpr h)

theorem negBot_lsc {X : Type*} [TopologicalSpace X] {f : X → WithBot ℝ}
    (hf : UpperSemicontinuous f) :
    LowerSemicontinuous fun x => negBot (f x) :=
  continuous_negBot.comp_upperSemicontinuous_antitone hf (fun _ _ h => negBot_le_negBot.mpr h)

end OAI.NumberTheory.BSD
