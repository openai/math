module

public import OAI.NumberTheory.Langlands.DG.Enh
public import OAI.NumberTheory.Langlands.DG.Kar.Completion.Basic
import OAI.NumberTheory.Langlands.DG.Kar.Proof

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Kar

open _root_.CategoryTheory Limits


/-- Every small stable DG category admits a completion. -/
theorem exists_completion (C : DGCat.{0}) [Stable C] :
    ∃ D, ∃ i : Strict C D, Completion i :=
  exists_completion' C

/-- Every such completion has the enhanced idempotent-completion
universal property (by restriction, a quasi-equivalence of enhanced
functor categories). -/
theorem Completion.universal {C D : DGCat.{0}} {i : Strict C D}
    (h : Completion i) (A : DGCat.{0}) [IsIdempotentComplete A.Obj] :
    (i.bar.pull A).QEquiv :=
  universal' h A

end Kar
end OAI.NumberTheory.Langlands.DG
