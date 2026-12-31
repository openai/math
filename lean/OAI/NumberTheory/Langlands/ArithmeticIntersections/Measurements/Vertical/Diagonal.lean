module

import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Slow diagonal filter

A compactness tool for ultrapowers of the component structures.
It permits arbitrary countable conjunctions while diagonalizing.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Filter

variable {Ω : Type} (F : Filter Ω)

/-- Diagonal choice of outer indices, tending sufficiently slowly to infinity:
whenever a relation holds for all sufficiently large fixed indices eventually
in the component filter, it holds eventually at diagonal indices. -/
def slow : Filter (Ω → ℕ) :=
  countableGenerate {s | ∃ p : ℕ → Ω → Prop, (∀ᶠ k in atTop, ∀ᶠ i in F, p k i) ∧
    s = {g | ∀ᶠ i in F, p (g i) i}}
deriving CountableInterFilter

variable {F}

theorem eventually_slow {p : ℕ → Ω → Prop} (h : ∀ᶠ k in atTop, ∀ᶠ i in F, p k i) :
    ∀ᶠ g in slow F, ∀ᶠ i in F, p (g i) i :=
  CountableGenerateSets.basic ⟨p,h,rfl⟩

theorem tendsto_slow : ∀ᶠ g in slow F, Tendsto g F atTop := by
  simp only [tendsto_atTop]
  refine eventually_countable_forall.mpr fun b => ?_
  exact eventually_slow (p := fun k _ => b ≤ k)
    ((eventually_ge_atTop b).mono fun _ h => .of_forall fun _ => h)

private theorem exists_diag {rank : Ω → ℕ} (hF : Tendsto rank F atTop) {A : Type} [Countable A]
    (p : A → ℕ → Ω → Prop) (h : ∀ a, ∀ᶠ k in atTop, ∀ᶠ i in F, p a k i) :
    ∃ g : Ω → ℕ, ∀ a, ∀ᶠ i in F, p a (g i) i := by
  classical
  cases isEmpty_or_nonempty A with
  | inl _ => exact ⟨rank, isEmptyElim⟩
  | inr _ =>
    obtain ⟨a,ha⟩ := exists_surjective_nat A
    have aux (n : ℕ) : ∃ k, ∀ᶠ i in F, ∀ j : Fin n, p (a j) k i := by
      apply Eventually.exists (f := atTop)
      simp only [eventually_all]
      exact fun j => h _
    choose k hk using aux
    let r (i : Ω) (n : ℕ) := ∀ j : Fin n, p (a j) (k n) i
    let m i := Nat.findGreatest (r i) (rank i)
    refine ⟨k ∘ m, ?_⟩
    rintro a'
    obtain ⟨j,rfl⟩ := ha a'
    filter_upwards [hk (j+1), hF.eventually (eventually_ge_atTop (j+1))] with i h₁ h₂
    have hjm : j+1 ≤ m i := Nat.le_findGreatest h₂ h₁
    have hm : r i (m i) := Nat.findGreatest_spec h₂ h₁
    exact hm ⟨j,hjm⟩

theorem slow_neBot {rank : Ω → ℕ} (hF : Tendsto rank F atTop) : (slow F).NeBot := by
  rw [← forall_mem_nonempty_iff_neBot]
  intro _ he
  obtain ⟨S,hs,hc,h⟩ := mem_countableGenerate_iff.mp he
  have : Countable S := hc
  choose p hp he using fun s : S => hs s.property
  obtain ⟨g,hg⟩ := exists_diag hF p hp
  refine ⟨g,h ?_⟩
  apply Set.mem_sInter.mpr
  intro s hs
  change g ∈ (⟨s, hs⟩ : S).val
  rw [he]
  exact hg _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

