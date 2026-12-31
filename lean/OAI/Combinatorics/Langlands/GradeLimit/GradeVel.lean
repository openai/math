module

public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Velocity flags from graded cut semantics

The score in a graded limiting lattice `M` obtained by the bracket rule on cuts.
Total definition (zero if not defined by this characterization); e.g. inputs are
physical flag rays, cut interpretation provided by `GradeLimit`. This operation
is called "velocity" for its use in the effective tangent theorem—here defining it
without mention of the base and staircase construction behind the cut interpretation.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands.GradeLimit

open NumberTheory.Langlands

variable {I : Type*} {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]

/-- Threshold bracket rule, cf. `RankLimit.HasScore`. -/
def IsVel (read : (∀ i, L i) → M) (d : ∀ i, Score2 (L i)) (z : Score2 M) : Prop :=
  ∀ t, z.gt t ≤ read (fun i => (d i).ge t) ∧ read (fun i => (d i).ge t) ≤ z.ge t

open scoped Classical in
/-- Velocity flag (when the bracket rule defines one). -/
def vel [CutOK M] (read : (∀ i, L i) → M) (d : ∀ i, Score2 (L i)) : Score2 M :=
  if h : ∃ z, IsVel read d z then h.choose else 0

variable {read : (∀ i, L i) → M} {d : ∀ i, Score2 (L i)} {z : Score2 M}

theorem IsVel.ge_eq (h : IsVel read d z) (t : ℝ) :
    z.ge t = ⨅ s, ⨅ (_ : s < t), read (fun i => (d i).ge s) := by
  apply le_antisymm (le_iInf₂ fun s hs => (z.ge_le_gt hs).trans (h s).1)
  rw [z.ge_eq]
  exact iInf₂_mono fun s _ => (h s).2

theorem IsVel.unique (h : IsVel read d z) {w : Score2 M} (h' : IsVel read d w) : z = w :=
  Score2.ext (funext fun t => (h.ge_eq t).trans (h'.ge_eq t).symm)

theorem IsVel.vel_eq [CutOK M] (h : IsVel read d z) : vel read d = z := by
  have hz : ∃ z, IsVel read d z := ⟨_, h⟩
  rw [vel, dite_eq_left hz]
  exact hz.choose_spec.unique h

end OAI.Combinatorics.Langlands.GradeLimit
