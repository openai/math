module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Order.Hom.Order
import Mathlib.Tactic.Ring

/-!
# Increasing events
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Polar

abbrev Event (ι : Type*) := (ι → Bool) →o Bool

variable {ι : Type*}

def bit (i : ι) : Event ι := ⟨(· i), fun _ _ h => h i⟩

open scoped Classical

def slice (i : ι) (b : Bool) (e : Event ι) : Event ι where
  toFun x := e (Function.update x i b)
  monotone' _ _ h := e.monotone (by
    intro j
    rcases eq_or_ne j i with rfl|hj <;> simp [*, Function.update]
    exact h j)

variable (i : ι)

lemma slice_le (e : Event ι) : slice i false e ≤ slice i true e := by
  intro x
  apply e.monotone
  intro j
  rcases eq_or_ne j i with rfl|hj <;> simp [*, Function.update]

lemma slice_new : slice i false (bit i) = ⊥ ∧ slice i true (bit i) = ⊤ := by
  constructor <;> ext <;> simp [slice, bit]

lemma slice_old (b) {j} (h : j ≠ i) : slice i b (bit j) = bit j := by
  ext; simp [slice, bit, h]

lemma slice_dep {e : Event ι} {s} (h : DependsOn e s) (b) : DependsOn (slice i b e) s := by
  intro x y a
  apply h
  intro j hj
  rcases eq_or_ne j i with rfl|g
  · simp
  · simpa [g] using a j hj

lemma slice_same {e : Event ι} {s} (h : DependsOn e s) (g : i ∉ s) (b) : slice i b e = e := by
  ext x
  apply h
  intro j hj
  have : j ≠ i := by rintro rfl; contradiction
  simp [this]

lemma slice_inf (b) (e f : Event ι) :
    slice i b (e ⊓ f) = slice i b e ⊓ slice i b f := rfl

lemma slice_sup (b) (e f : Event ι) :
    slice i b (e ⊔ f) = slice i b e ⊔ slice i b f := rfl

/-- A product law; we won't need nonnegativity here. -/
structure Law (ι : Type*) where
  P : Event ι → ℝ
  bot : P ⊥ = 0
  top : P ⊤ = 1
  modLaw (e f) : P (e ⊓ f) + P (e ⊔ f) = P e + P f
  indep {e f : Event ι} {s t} : DependsOn e s → DependsOn f t → Disjoint s t →
    P (e ⊓ f) = P e * P f

namespace Law

def zero (ι : Type*) : Law ι where
  P e := if e ⊥ then 1 else 0
  bot := by simp
  top := by simp
  modLaw e f := by
    cases h : e ⊥ <;> cases k : f ⊥ <;> simp [h,k]
  indep {e f} _ _ _ := by
    cases h : e ⊥ <;> cases k : f ⊥ <;> simp [h,k]

variable (L : Law ι)

/-- Replace bit i with an independent bit. -/
def next (p : ℝ) : Law ι where
  P e := (1-p) * L.P (slice i false e) + p * L.P (slice i true e)
  bot := by
    change (1-p) * L.P ⊥ + p * L.P ⊥ = 0
    rw [L.bot]; ring
  top := by
    change (1-p) * L.P ⊤ + p * L.P ⊤ = 1
    rw [L.top]; ring
  modLaw e f := by
    simp only [slice_inf,slice_sup]
    rw [add_add_add_comm, ←mul_add, ←mul_add, L.modLaw, L.modLaw]
    ring
  indep {e f s t} h k d := by
    rw [slice_inf,slice_inf,
      L.indep (slice_dep i h _) (slice_dep i k _) d,
      L.indep (slice_dep i h _) (slice_dep i k _) d]
    by_cases g : i ∈ s
    · rw [slice_same i k (Set.disjoint_left.mp d g), slice_same i k (Set.disjoint_left.mp d g)]
      ring
    · rw [slice_same i h g, slice_same i h g]
      ring

lemma next_new (p) : (L.next i p).P (bit i) = p := by
  simp only [next, (slice_new i).1, (slice_new i).2, L.bot, L.top]
  ring

lemma next_old (p) {j} (h : j ≠ i) : (L.next i p).P (bit j) = L.P (bit j) := by
  simp only [next, slice_old i _ h]
  ring

end Law
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Polar
