module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.SquareImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

/-- To prove a statement about positive-dimensional absolutely simple abelian
varieties, we may assume a surface presentation. Existence via a biextension
with ample diagonal and normally generated projective embedding. -/
lemma surface_reduce (P : ∀ (K : Level), AV K → Prop)
    (h : ∀ X : Surface, P X.K X.A) (K : Level) (A : AV K)
    (hp : 0 < A.dim) (hs : AbsSimple A) : P K A := by
  exact surface_reduce_impl P h K A hp hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
