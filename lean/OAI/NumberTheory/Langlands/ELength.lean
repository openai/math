module

public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.Basic.ENNReal.Real

/-!
# Extended (possibly infinite) length

For ultralimits without a boundedness condition.
As with real measurements, one may work with explicit `ℓ : Length C ℝ≥0∞`
or use the class `EMeasured` to select a canonical faithful extended length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac ENNReal

variable {C : Ac} [Abel C]

namespace Length

/-- Real to extended. -/
def en (ℓ : Length C ℝ) : Length C ℝ≥0∞ where
  toFun X := ENNReal.ofReal (ℓ X)
  zero := by simp
  add h := by rw [ℓ.add h, ENNReal.ofReal_add (ℓ.nonneg _) (ℓ.nonneg _)]
  nonneg _ := bot_le

@[simp]
theorem en_apply (ℓ : Length C ℝ) (X : C) :
    ℓ.en X = ENNReal.ofReal (ℓ X) := rfl

variable (ℓ : Length C ℝ≥0∞)

/-- Scale. -/
def eScale (c : ℝ≥0∞) : Length C ℝ≥0∞ where
  toFun X := c * ℓ X
  zero := by simp
  add h := by rw [ℓ.add h, mul_add]
  nonneg _ := bot_le

@[simp]
theorem eScale_apply (c : ℝ≥0∞) (X : C) : ℓ.eScale c X = c * ℓ X := rfl

/-- Extended to real when finite. -/
def toReal (h : ∀ X, ℓ X ≠ ⊤) : Length C ℝ where
  toFun X := (ℓ X).toReal
  zero := by simp
  add p := by rw [ℓ.add p, ENNReal.toReal_add (h _) (h _)]
  nonneg _ := ENNReal.toReal_nonneg

@[simp]
theorem toReal_apply (h : ∀ X, ℓ X ≠ ⊤) (X : C) :
    ℓ.toReal h X = (ℓ X).toReal := rfl

@[simp]
theorem en_toReal (h : ∀ X, ℓ X ≠ ⊤) :
    (ℓ.toReal h).en = ℓ :=
  Length.ext fun X => ENNReal.ofReal_toReal (h X)

theorem Faithful.en {ℓ : Length C ℝ} (p : ℓ.Faithful) : ℓ.en.Faithful :=
  fun X h => p X (le_antisymm (ENNReal.ofReal_eq_zero.mp h) (ℓ.nonneg _))

theorem Faithful.toReal {ℓ : Length C ℝ≥0∞} (p : ℓ.Faithful) (h : ∀ X, ℓ X ≠ ⊤) :
    (ℓ.toReal h).Faithful :=
  fun X z => p X ((ENNReal.toReal_eq_zero_iff _).mp z |>.resolve_right (h X))

/-- Extended gap: like the directed rank gap, but for infinite length objects too. -/
def eGap {X : C} (S T : Sb X) : ℝ≥0∞ := ℓ.rk (S.incl ≫ₐ T.proj)

/-- Extended subobject distance. -/
def sbEDist {X : C} (S T : Sb X) : ℝ≥0∞ := ℓ.eGap S T + ℓ.eGap T S

/-- Completeness of subobject distances. -/
def EComplete : Prop :=
  ∀ (X : C) (s : ℕ → Sb X),
    (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, ℓ.sbEDist (s i) (s j) < ε) →
    ∃ S, ∀ ε > 0, ∃ N, ∀ i ≥ N, ℓ.sbEDist (s i) S < ε

end Length

/-- A distinguished faithful extended length. -/
class EMeasured (C : Ac) [Abel C] where
  elen : Length C ℝ≥0∞
  faithful : elen.Faithful

def elen (C : Ac) [Abel C] [EMeasured C] : Length C ℝ≥0∞ := EMeasured.elen

theorem elen_faithful (C : Ac) [Abel C] [EMeasured C] : (elen C).Faithful :=
  EMeasured.faithful

class ELengthComplete (C : Ac) [Abel C] [EMeasured C] : Prop where
  complete : (elen C).EComplete

/-- Not a global instance, to avoid diamonds when the measured structure is
itself derived from `EMeasured` under a finiteness hypothesis. -/
@[instance_reducible]
def EMeasured.ofMeasured (C : Ac) [Abel C] [Measured C] : EMeasured C where
  elen := (len C).en
  faithful := (len_faithful C).en

end OAI.NumberTheory.Langlands
