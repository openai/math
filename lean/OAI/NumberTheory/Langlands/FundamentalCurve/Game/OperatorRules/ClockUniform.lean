module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PairingUniform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! # Two growth bounds used for clocks -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open TimeGroup CategoryTheory

variable {k : Type} [Field k] {G : Ground} {g : Game G k} {A : Arena G}
  {s : Scores A g.R} {c : Context G.Z} (h : g.OperatorRules s)
include h

namespace OperatorRules

private theorem gr (a : g.Chart c) :
    s.Growth c (fun x => g.read x a) := by
  obtain ⟨I,hI⟩ := a.cover
  exact h.growth ((g.stage c).mem_word I a |>.mp hI).bg

variable [s.Play g.model]

/-- Powers of any element in any context satisfy uniform growth. -/
theorem uniform_powers (a : g.Chart c) :
    g.Uniform s c (fun n : ℕ => a ^ n) (fun n => n + 1) := by
  intro y
  obtain ⟨C,hC,hg⟩ := h.gr a y
  refine ⟨C,hC,fun x hxy n => ?_⟩
  induction n with
  | zero =>
    simp only [pow_zero, map_one, s.height_one, Nat.cast_zero, zero_add, mul_one]
    exact mul_nonneg hC (Finset.sum_nonneg fun _ _ => (scale_pos _).le)
  | succ n ih =>
    dsimp only
    rw [pow_succ, map_mul, Nat.cast_succ, mul_add, mul_one, add_mul]
    exact (s.mul.height (h.strict _ _).rat (h.strict _ _).rat).trans (add_le_add ih (hg x hxy))

local notation "Unary" => Context.free G.Z 1

/-- Any unary chart elements pulled along a record satisfy uniform growth for
some costs. -/
theorem uniform_unary {u : c ⟶ Unary} (r : g.Plan u)
    {ι : Type} (a : ι → g.Chart Unary) :
    ∃ cost, (∀ i, 1 ≤ cost i) ∧ g.Uniform s c (fun i => g.map r (a i)) cost := by
  choose C hC hg using fun i => h.gr (a i) 1
  refine ⟨fun i => max 1 (C i), fun _ => le_max_left .., fun _ =>
    ⟨scale (u.label 0).z, (scale_pos _).le, fun x _ i => ?_⟩⟩
  dsimp only
  rw [g.read_map, (s.pres_move _).height (h.strict _ _).rat, mul_one]
  refine (hg i (u.act x) ?_).trans ?_
  · intro i j h
    cases (Context.free_rel i j).mp h
    simp
  · rw [Fin.sum_univ_one]
    change C i * scale ((u.label 0).z * x (u.label 0).leg) ≤ _
    rw [scale_mul, ← mul_assoc, mul_comm (C i)]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (le_max_right ..) (scale_pos _).le
    · exact Finset.single_le_sum (f := fun j => scale (x j)) (fun _ _ => (scale_pos _).le)
        (Finset.mem_univ _)
    · exact (scale_pos _).le
    · exact mul_nonneg (scale_pos _).le (le_max_of_le_left zero_le_one)

end OperatorRules
end OAI.NumberTheory.Langlands.FundamentalCurve.Game
