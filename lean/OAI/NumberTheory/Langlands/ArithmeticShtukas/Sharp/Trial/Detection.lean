module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Tests
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Space.Blocks
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Space.Budgets
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Trial.Plan.Forcing

/-!
# Detection by extreme weights and bound on tests

This standalone pair of results supplements P5, not replacing the
specialized variant used in the main dependency tree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

namespace Trial

/-- P5, proposition detec:main, including second conclusion.
The reverse comparison is parameterized by `u`. `Returns` can express
arbitrary returning stations; see also `Trial.morning_returns` in
`Return` for existence. -/
theorem detection (t u : Trial n)
    {A H : Weight n} {c d : ℝ} (peak : t.Peak A H c) (feasible : t.Feasible)
    (peak_rev : u.Peak H A d) (feasible_rev : u.Feasible) :
    A = H ∧ ∀ L, t.Returns L → ∀ᶠ s in L, ∃ aux, t.Forced A c s aux := by
  have eqn : A = H := suffix_ext fun j =>
    (u.suffix_bound peak_rev feasible_rev j).antisymm (t.suffix_bound peak feasible j)
  refine ⟨eqn, fun L ret => ?_⟩
  subst H
  obtain ⟨x, dx⟩ := t.X.exists_degree
  obtain ⟨y, dy⟩ := t.Y.exists_degree
  exact (Plan.forcing (t := t) ⟨A, c, peak, x, y, dx, dy, L, ret⟩).mono
    fun _ h => h.imp fun _ hf => hf.1

/-- P5, proposition detec:count. -/
theorem count (t : Trial n) {A : Weight n} {c : ℝ} (peak : t.Peak A A c)
    (X : t.X.Blocks) (Y : t.Y.Blocks)
    {L : Filter (Stop n)} (ret : t.Returns L) :
    ∀ᶠ s in L, ∃ aux, t.Forced A c s aux ∧ t.Few A (X.cost + Y.cost) aux :=
  Plan.forcing (t := t) ⟨A, c, peak, X.cost, Y.cost, X.degree, Y.degree, L, ret⟩

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
