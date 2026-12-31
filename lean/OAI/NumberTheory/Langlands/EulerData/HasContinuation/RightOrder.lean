module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.EulerData.Algebra

/-!
# Finite Euler orders via agreement off a finite set
-/

public section

namespace OAI.NumberTheory.Langlands.EulerData.HasContinuation

open Filter

variable {F : Type} [Field F] [NumberField F] {D E : EulerData F}
  {s : ℂ} {a : ℝ}

theorem ord_le_of_cofinite (hd : D.HasContinuation) (he : E.HasContinuation)
    (hg : E.HasGrowth a) (hs : a < s.re)
    (h : ∀ᶠ v in cofinite, D.roots v = E.roots v) :
    D.L.ord s ≤ E.L.ord s := by
  let S := (mem_cofinite.mp h).toFinset
  rw [← he.ord_L_omit S hg hs]
  have em : (D.omit S).roots = (E.omit S).roots := by
    funext v
    rw [roots_omit, roots_omit]
    split
    · rfl
    · by_contra hn
      exact ‹v ∉ S› ((mem_cofinite.mp h).mem_toFinset.mpr hn)
  rw [← (hd.omit S).L_eq_of_roots em]
  exact hd.ord_L_le_omit S _

theorem regular_local (hd : D.HasContinuation) (he : E.HasContinuation)
    (hg : E.HasGrowth a) (hs : a < s.re)
    (h : ∀ᶠ v in cofinite, D.roots v = E.roots v) (le : E.L.ord s ≤ D.L.ord s)
    (v : FinPlace F) :
    0 ≤ (D.localFinite v).ord s := by
  have H : ∀ᶠ u in cofinite, (D.omit {v}).roots u = E.roots u := by
    filter_upwards [h, eventually_cofinite_ne v] with u hu hne
    simpa [roots_omit, hne] using hu
  have hi := (hd.omit _).ord_le_of_cofinite he hg hs H
  rw [hd.L_omit, MerUnits.ord_div, Finset.prod_singleton] at hi
  omega

end OAI.NumberTheory.Langlands.EulerData.HasContinuation
