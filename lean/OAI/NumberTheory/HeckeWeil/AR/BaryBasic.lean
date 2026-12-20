module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import OAI.NumberTheory.HeckeWeil.AR.Polar

/-!
# Barycenters of finite uniform distributions

Strong convexity and completeness give the optimizer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped BigOperators

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Cat X]

def barCost (x : ι → X) (p : X) : ℝ :=
  𝔼 i, dist (x i) p ^ 2

private def argmin (F : X → ℝ) : X := by
  classical
  exact if h : ∃ p, IsMinOn F Set.univ p then h.choose else 0

/-- For a nonempty family, the unique minimizer of average squared distance. -/
@[no_expose] def bar (x : ι → X) : X :=
  argmin (barCost x)

lemma bar_eq_of_test {x : ι → X} {y : κ → X}
    (h : ∀ f : X → ℝ, (𝔼 i, f (x i)) = 𝔼 i, f (y i)) :
    bar x = bar y :=
  congrArg argmin (funext fun p => h (fun z => dist z p ^ 2))

lemma barCost_nonneg (x : ι → X) (p : X) : 0 ≤ barCost x p :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

variable [Nonempty ι]

lemma barCost_quad (x : ι → X) : Quad Set.univ (barCost x) := by
  intro a _ b _ t
  have h := Finset.expect_le_expect (s := Finset.univ) (fun i _ => cn a b t (x i))
  rwa [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, ← Finset.mul_expect] at h

lemma bar_min (x : ι → X) : IsMinOn (barCost x) Set.univ (bar x) := by
  have hc : Continuous (fun p => barCost x p) := by
    simp only [barCost, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hb : BddBelow (barCost x '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact barCost_nonneg ..
  have h : ∃ p, IsMinOn (barCost x) Set.univ p := by
    obtain ⟨p, _, hp⟩ := (barCost_quad x).exists_min .univ isClosed_univ.isComplete
      ⟨0, trivial⟩ hb (fun _ => isClosed_univ.inter (isClosed_le hc continuous_const))
    exact ⟨p, hp⟩
  rw [bar, argmin, dite_eq_left h]
  exact h.choose_spec

lemma bar_eq {x : ι → X} {p : X} (h : barCost x p ≤ barCost x (bar x)) :
    bar x = p :=
  ((barCost_quad x).unique .univ trivial (bar_min x) trivial h).symm

@[simp] lemma bar_const (x : X) : bar (fun _ : ι => x) = x :=
  bar_eq ((show barCost (fun _ : ι => x) x ≤ 0 by simp [barCost]).trans (barCost_nonneg ..))

end OAI.NumberTheory.HeckeWeil.AR
