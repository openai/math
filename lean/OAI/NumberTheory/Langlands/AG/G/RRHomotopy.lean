module

public import OAI.NumberTheory.Langlands.AG.RR
public import OAI.NumberTheory.Langlands.AG.BivHomotopy
public import OAI.NumberTheory.Langlands.AG.Leading

/-!
# Homotopy invariance of G
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k] {X Y : Space k} [QP X] [QP Y]

lemma G.grading_lower [GBasic k] [GSplitAPI k] :
    gradeLE (G.grading X) (-1) = ⊥ := by
  have e : dimLE X (-1) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x =>
    (lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (iDim_nonneg x)).not_ge
  rw [← G.incl_range, e]
  refine bot_unique ?_
  rintro _ ⟨x,rfl⟩
  rw [G.empty x, map_zero]
  exact Submodule.zero_mem _

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]
  [GBasic k] [GComparison k] [RRFlatAPI k]

lemma G.pull_bijective {f : X ⟶ Y} {d : ℕ} (h : BFlat f d)
    (e : Function.Bijective (flatOp f).eval) :
    Function.Bijective (G.pull f Set.univ Set.univ) := by
  refine (filt_pull h).bijective (G.split Y) (G.split X) ?_ G.grading_lower
  rw [← Function.Bijective.of_comp_iff' (G.rr_bijective X), Function.comp_def]
  simp_rw [rr_pull_part h]
  exact e.comp (G.rr_bijective Y)

lemma G.pull_bijective_of_homotopy {f : X ⟶ Y} {d : ℕ} (h : BFlat f d)
    (e : (flatOp f).Homotopy (-d)) :
    Function.Bijective (G.pull f Set.univ Set.univ) :=
  G.pull_bijective h e.bijective.eval

end OAI.NumberTheory.Langlands.AG
