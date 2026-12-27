module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Rank.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len

/-!
# Sensors

We measure projectives over our log ring with "sensors" landing
in abelian categories. Each sensor determines ranks via the length
on its target, and the full rank is often the supremum of such ranks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped ENNReal

namespace BSD.Log

variable {D : Type*}

/-- Family category, including the sensor index. -/
abbrev SensorPi (C : D → Type*) (I : Type) := ∀ i : I × D, C i.2

/-- System of abelian categories with lengths. -/
structure SizeSystem (C : D → Type*) [∀ d, Category* (C d)] [∀ d, Abelian (C d)] where
  /-- Length in each realization (can already incorporate weight). -/
  len (d : D) : Len (C d) ℝ≥0∞

variable {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]

def SizeSystem.Faithful (E : SizeSystem C) : Prop :=
  ∀ d, (E.len d).Faithful

/-- Sensors, i.e. realizations of projectives in the categories
of a `SizeSystem`. -/
structure SensorSystem (R : Type*) [Ring R] (C : D → Type*)
    [∀ d, Category* (C d)] [∀ d, Abelian (C d)] extends SizeSystem C where
  eval (d : D) : Raw R ⥤ C d
  [additive (d : D) : (eval d).Additive]


namespace SensorSystem

attribute [instance] additive

variable {R : Type*} [Ring R]
variable (F : SensorSystem R C)

/-- Sensor supremum rank. -/
def size {X Y : Raw R} (f : X ⟶ Y) : ℝ≥0∞ :=
  ⨆ d, (F.len d).rk ((F.eval d).map f)

@[simp] lemma size_id (X : Raw R) :
    F.size (𝟙 X) = ⨆ d, F.len d ((F.eval d).obj X) := by simp [size]

@[simp] lemma size_zero (X Y : Raw R) :
    F.size (0 : X ⟶ Y) = 0 := by simp [size]

/-- The rank is the supremum of the sensor ranks. -/
def Measures (r : Rank R) : Prop :=
  ∀ ⦃X Y : Raw R⦄ (f : X ⟶ Y), F.size f = ENNReal.ofReal (r.raw f)

/-- Two properties for constructing a rank. -/
structure Regular : Prop where
  detects : ∀ ⦃f : standard R 1 ⟶ standard R 1⦄, F.size f = 0 → f = 0
  normalized : F.size (𝟙 (standard R 1)) = 1

lemma regular_of_joint (hf : F.Faithful)
    (hj : ∀ f : standard R 1 ⟶ standard R 1, (∀ d, (F.eval d).map f = 0) → f = 0)
    (hn : (⨆ d, F.len d ((F.eval d).obj (standard R 1))) = 1) :
    F.Regular where
  detects f h := hj f <| by
    intro d
    apply ((F.len d).rk_eq_zero (hf d) _).mp
    exact nonpos_iff_eq_zero.mp ((le_iSup (fun d => (F.len d).rk ((F.eval d).map f)) d).trans h.le)
  normalized := (F.size_id _).trans hn

variable {F} {r : Rank R} {X Y : Raw R}

namespace Measures

lemma size_eq_zero (h : F.Measures r) (f : X ⟶ Y) :
    F.size f = 0 ↔ f = 0 := by
  rw [h, ENNReal.ofReal_eq_zero, ← r.raw_eq_zero_iff f]
  exact ⟨fun e => le_antisymm e (r.raw_nonneg _), le_of_eq⟩

lemma detects (h : F.Measures r) {f : X ⟶ Y}
    (hf : ∀ d, (F.eval d).map f = 0) : f = 0 :=
  (h.size_eq_zero f).mp (by simp [size, hf])

lemma regular (h : F.Measures r) : F.Regular where
  detects _ := (h.size_eq_zero _).mp
  normalized := by
    rw [h, show r.raw (𝟙 (standard R 1)) = 1 from r.normalized, ENNReal.ofReal_one]

lemma rk_le (h : F.Measures r) (f : X ⟶ Y) (d : D) :
    (F.len d).rk ((F.eval d).map f) ≤ ENNReal.ofReal (r.raw f) := by
  rw [← h]
  exact le_iSup (fun d => (F.len d).rk ((F.eval d).map f)) d

lemma len_le (h : F.Measures r) (X : Raw R) (d : D) :
    F.len d ((F.eval d).obj X) ≤ ENNReal.ofReal (r.raw (𝟙 X)) := by
  simpa using h.rk_le (𝟙 X) d

lemma len_lt_top (h : F.Measures r) (X : Raw R) (d : D) :
    F.len d ((F.eval d).obj X) < ⊤ :=
  (h.len_le X d).trans_lt ENNReal.ofReal_lt_top

end Measures

end SensorSystem

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
