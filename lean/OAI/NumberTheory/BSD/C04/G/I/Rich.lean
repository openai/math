module
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Inner ultrafilter index

Conditioned on the base index we have a uniformly random scale tuple.
Lift the base filter to an ultrafilter on the joint index which includes
all events of conditional probability tending to 1 (we use the
expectation form of this statement).
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C04.G

open Filter
open scoped BigOperators

variable {N : Type} (l : Filter N) (J : N → Type) [∀ n, Fintype (J n)]

private def highProb : Filter (Sigma J) where
  sets := {s | ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l,
    ∃ e : J n → ℝ, (∀ j, 0 ≤ e j) ∧ (𝔼 j, e j) < ε ∧ ∀ j, e j < 1 → ⟨n,j⟩ ∈ s}
  univ_sets ε hε := Eventually.of_forall (fun _ =>
    ⟨fun _ => 0, fun _ => le_rfl, by simpa, fun _ _ => Set.mem_univ _⟩)
  sets_of_superset hx h ε hε := by
    filter_upwards [hx ε hε] with n hn
    obtain ⟨e,h₁,h₂,h₃⟩ := hn
    exact ⟨e,h₁,h₂,fun j hj => h (h₃ j hj)⟩
  inter_sets hx hy ε hε := by
    filter_upwards [hx _ (half_pos hε), hy _ (half_pos hε)] with n hn hn'
    obtain ⟨e,h₁,h₂,h₃⟩ := hn
    obtain ⟨f,h₄,h₅,h₆⟩ := hn'
    refine ⟨fun j => e j + f j, fun j => add_nonneg (h₁ j) (h₄ j), ?_, ?_⟩
    · rw [Finset.expect_add_distrib]
      exact (add_lt_add h₂ h₅).trans_eq (add_halves ε)
    · exact fun j h => ⟨h₃ j ((le_add_of_nonneg_right (h₄ j)).trans_lt h),
        h₆ j ((le_add_of_nonneg_left (h₁ j)).trans_lt h)⟩

variable [l.NeBot] [∀ n, Nonempty (J n)]

private instance : (highProb l J).NeBot := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  intro h
  obtain ⟨n,e,-,h₁,h₂⟩ := (h 1 zero_lt_one).exists
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h₁
  exact h₂ j hj

def rich : Ultrafilter (Sigma J) := Ultrafilter.of (highProb l J)

theorem rich_ev {p : Sigma J → Prop} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∃ e : J n → ℝ, (∀ j, 0 ≤ e j) ∧
      (𝔼 j, e j) < ε ∧ ∀ j, e j < δ → p ⟨n,j⟩) :
    ∀ᶠ i in (rich l J).toFilter, p i := by
  apply Ultrafilter.of_le
  intro ε hε
  filter_upwards [h _ (mul_pos hε hδ)] with n hn
  obtain ⟨e,h₁,h₂,h₃⟩ := hn
  refine ⟨fun j => e j / δ, fun j => div_nonneg (h₁ j) hδ.le, ?_, ?_⟩
  · rwa [← Finset.expect_div, div_lt_iff₀ hδ]
  · exact fun j hj => h₃ j ((div_lt_one hδ).mp hj)

theorem rich_fst : Tendsto Sigma.fst (rich l J).toFilter l := by
  intro s hs
  change ∀ᶠ i in (rich l J).toFilter, i.1 ∈ s
  apply rich_ev l J zero_lt_one
  intro ε hε
  filter_upwards [hs] with n hn
  exact ⟨fun _ => 0, fun _ => le_rfl, by simpa, fun _ _ => hn⟩

end OAI.NumberTheory.BSD.C04.G
