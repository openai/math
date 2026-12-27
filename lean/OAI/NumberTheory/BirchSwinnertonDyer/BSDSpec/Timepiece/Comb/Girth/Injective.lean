module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Girth.Plan.Graded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.MotionAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Phase

/-!
# Transfer of injectivity

The motion theorem gives, in our application, a graded model with translations
for our phase, with no increase in a desired rank. Use this to transfer
window injectivity to the original path.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Girth

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {p : Nat.Primes} {k : ℕ}
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

/-- Obtain graded models at this phase, carrying a test. -/
structure Found (N : Net (V p) X) (q : Phase p) : Prop where
  pos : 0 < len X
  model (t : Aim (V p)) :
    ∃ (D : Type (max u v 1)) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D)
      (Y : D) (N' : Net (V p) Y), Focus p N N' q ∧ t.score N ≤ t.score N'

namespace Plan

variable (P : Plan p) (N : Net (V p) X)

lemma phase_step : phase p P.step = phase p P.h := by
  obtain ⟨j,hj⟩ := P.pow
  have k := phase_zpow_mul p j P.step_pos
  have w : (p : ℝ) ^ (j : ℤ) = P.n := by rw [zpow_natCast, hj]; push_cast; rfl
  rw [w, P.n_mul_step] at k
  exact k.symm

variable {a : V p → ℝ} {t u : ℝ} {s : Finset (Cell (V p))}

/-- Test box covers the input and output supports. -/
def Fits (c a : V p → ℝ) (t u : ℝ) (s : Finset (Cell (V p))) : Prop :=
  cells c (P.input a t u) ⊆ s ∧ cells c (P.output t u) ⊆ s

lemma exists_fits (a t u) : ∃ s, P.Fits N.c a t u s := by
  obtain ⟨s₁,h₁⟩ := cells_finset N.pos (P.input_bdd a t u)
  obtain ⟨s₂,h₂⟩ := cells_finset N.pos (P.output_bdd t u)
  refine ⟨s₁ ∪ s₂, ?_⟩
  rw [Fits, Finset.coe_union]
  exact ⟨h₁.trans Set.subset_union_left, h₂.trans Set.subset_union_right⟩

lemma rank_test (hs : P.Fits N.c a t u s) :
    RankEq (N.eval (P.test a t u)).act ((N.eval (P.test a t u)).boxRank s s) := by
  apply LM.rankEq_of_box
  rw [eval_test, ← mul_assoc (LM.crop _), mul_assoc _ _ (LM.crop _), N.cut_crop hs.1,
    ← route_output, ← mul_assoc (LM.crop _), N.crop_cut hs.2]

lemma detects_rank (hs : P.Fits N.c a t u s) :
    P.Detects N a t u ↔
      N.density * vol (P.input a t u) ≤ (N.eval (P.test a t u)).boxRank s s := by
  have hi := N.rank_cut (P.input_bdd a t u)
  have ho := P.rank_test N hs
  rw [detects_iff]
  constructor
  · exact ho.ge_of_ker_le hi
  · intro h
    exact (hi.ker_eq ho (by
      intro x hx
      rw [LinearMap.mem_ker] at *
      rw [eval_test, LM.act_mul, hx, map_zero]) h).ge

lemma detects_score (hs : P.Fits N.c a t u s) (h : 0 < len X) :
    P.Detects N a t u ↔
      (Aim.low (P.test a t u) s).score N ≤ -(vol (P.input a t u) / ∏ i, N.c i) := by
  rw [detects_rank _ _ hs, Aim.score, neg_le_neg_iff, le_div_iff₀ h, Geometry.density,
    div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (len X)]

/-- Injectivity on a path. -/
theorem detects (found : Found N (phase p P.h)) (a t u) : P.Detects N a t u := by
  obtain ⟨s,hs⟩ := P.exists_fits N a t u
  obtain ⟨D,cat,ab,l,Y,M,w,h⟩ := found.model (.low (P.test a t u) s)
  apply (P.detects_score N hs found.pos).mpr
  apply h.trans
  have hs' : P.Fits M.c a t u s := by rwa [w.c_eq]
  rw [← w.c_eq, ← P.detects_score M hs' w.pos]
  obtain ⟨U,thin⟩ := w.translation P.step P.step_pos P.phase_step
  exact P.graded U w.graded w.killed thin a t u

end Plan
end Girth
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
