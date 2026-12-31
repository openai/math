module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# Predicates for ranges of cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.DC

open Function

variable {R : Type} [Ring R]

/-- Cohomology vanishes in degrees below `n`. -/
def AtLeast (X : DC R) (n : ℤ) : Prop := ∀ i, i < n → X.Van i

/-- Cohomology vanishes in degrees above `n`. -/
def AtMost (X : DC R) (n : ℤ) : Prop := ∀ i, n < i → X.Van i

def Pure (X : DC R) (n : ℤ) : Prop := ∀ i, i ≠ n → X.Van i

/-- No negative parts. -/
def Nonneg (X : DC R) : Prop := ∀ i, i < 0 → ∀ x, X.p i x = 0

variable {X Y : DC R} {n m : ℤ}

theorem AtLeast.mono (h : X.AtLeast n) (hm : m ≤ n) : X.AtLeast m :=
  fun i hi => h i (hi.trans_le hm)

theorem AtMost.mono (h : X.AtMost n) (hm : n ≤ m) : X.AtMost m :=
  fun i hi => h i (hm.trans_lt hi)

theorem Pure.atLeast (h : X.Pure n) : X.AtLeast n := fun i hi => h i hi.ne

theorem Pure.atMost (h : X.Pure n) : X.AtMost n := fun i hi => h i hi.ne'

theorem pure_iff : X.Pure n ↔ X.AtLeast n ∧ X.AtMost n :=
  ⟨fun h => ⟨h.atLeast,h.atMost⟩, fun h i hi => (lt_or_gt_of_ne hi).elim (h.1 i) (h.2 i)⟩

theorem Hom.Quasi.van_iff {f : X ⟶d Y} (h : f.Quasi) (i : ℤ) : X.Van i ↔ Y.Van i :=
  ⟨fun _ => (h i).surjective.subsingleton, fun _ => (h i).injective.subsingleton⟩

theorem Hom.Quasi.atLeast_iff {f : X ⟶d Y} (h : f.Quasi) : X.AtLeast n ↔ Y.AtLeast n := by
  simp only [AtLeast,h.van_iff]

theorem Hom.Quasi.atMost_iff {f : X ⟶d Y} (h : f.Quasi) : X.AtMost n ↔ Y.AtMost n := by
  simp only [AtMost,h.van_iff]

theorem Hom.Quasi.pure_iff {f : X ⟶d Y} (h : f.Quasi) : X.Pure n ↔ Y.Pure n := by
  simp only [Pure,h.van_iff]

theorem Nonneg.atLeast (h : X.Nonneg) : X.AtLeast 0 :=
  fun i hi => X.van_of i (h i hi)

theorem Nonneg.pure (h : X.Nonneg) (h' : X.AtMost 0) : X.Pure 0 :=
  pure_iff.mpr ⟨h.atLeast,h'⟩

theorem Nonneg.of_inj (h : Y.Nonneg) (f : X ⟶d Y) (hf : Injective f.f) : X.Nonneg := by
  intro i hi x
  apply hf
  rw [← f.p_f, h i hi, map_zero]

theorem Nonneg.of_surj (h : X.Nonneg) (f : X ⟶d Y) (hf : Surjective f.f) : Y.Nonneg := by
  intro i hi y
  obtain ⟨x,rfl⟩ := hf y
  rw [f.p_f, h i hi, map_zero]

theorem Nonneg.inj (h : X.Nonneg) : Injective (X.mkH 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [mkH_eq_zero, mem_boundaries] at hx
  obtain ⟨y,e⟩ := hx
  apply Subtype.ext
  calc
    (x : X) = X.p 0 (X.d y) := by rw [e, (mem_cycles.mp x.2).1]
    _ = 0 := by rw [pd, h _ (by decide), map_zero]

theorem Nonneg.bij (h : X.Nonneg) : Bijective (X.mkH 0) :=
  ⟨h.inj, X.mkH_surjective 0⟩

theorem Nonneg.cycle_zero (h : X.Nonneg) (hv : X.Van 0) (x : X.cycles 0) : x = 0 :=
  h.inj (hv.elim ..)

end OAI.NumberTheory.Langlands.BlochKato.TP.DC
