module

public import OAI.NumberTheory.Langlands.DG.Strict.RLP.Diamond
public import OAI.NumberTheory.Langlands.DG.Weak
import OAI.NumberTheory.Langlands.DG.Cell.Flag.FibDiamond

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-- Strict matching-object lift across an embedding, given a compatible
corner of isomorphisms. -/
theorem Strict.Fib.rlp {A B : DGCat.{0}} {p : Strict A B} (h : p.Fib) : p.RLP := by
  intro K L r m
  exact Cell.Flag.fill_corner (r.pull A) (p.post L) (p.post K) (r.pull B) (p.post_pull r)
    (Cell.surj_post h K) (Cell.Flag.diamond m h)

end OAI.NumberTheory.Langlands.DG
