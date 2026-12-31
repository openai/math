module

public import OAI.NumberTheory.Langlands.AG.Net
public import OAI.NumberTheory.Langlands.AG.EQC.Tensor

/-! # EQC cohomology modules of a weak complex -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory Mesh

variable {k : Type} [Field k]
variable {X : Space k} {G : GD X} (P : WPerf X G.steps)

def CohoRep (n : ℤ) (M : EQC G) :=
  ∃ e : M.md ⟶ P.cd.H n, MD.Bij e.net

/-- A module modeling cohomology over the net (junk if none exists) -/
def coho (n : ℤ) : EQC G :=
  letI : Nonempty (EQC G) := ⟨EQC.unit G⟩
  Classical.epsilon (CohoRep P n)

lemma cohoRep_coho {n} (h : ∃ M, CohoRep P n M) : CohoRep P n (coho P n) := by
  let : Nonempty (EQC G) := ⟨EQC.unit G⟩
  exact Classical.epsilon_spec h

end OAI.NumberTheory.Langlands.AG.Dormant
