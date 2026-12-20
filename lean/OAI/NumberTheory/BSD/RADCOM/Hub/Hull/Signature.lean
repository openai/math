module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Certificate
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Subcarpet

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open OAI.NumberTheory.BSD.RADCOM.Log

structure Anchors.Hull {I : Type 1} {V : Coh} (A : V.Anchors I)
    (M : Expr I → Set V.G.Cut) : Prop extends A.Sublattices M where
  dense : A.DenseIn M
  framed : A.Framed M
  opt (x) {n : ℕ} (p : Pens (Fin n) V.G.Cut) (t : ℝ) :
    p.Nonneg → (∀ i, p.tgt i ∈ M x) →
      ∃ X ∈ M x, (V.D (A.bun x)).POpt p t X

class HullTheory : Prop where
  hull {I : Type 1} {V : Coh} [V.Core] {A : V.Anchors I} {M} : A.Hull M →
    ∃ (W : Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (B : W.Anchors I)
      (P : Comparison B A), B.Covers ∧ P.Onto M ∧ P.Deep

end OAI.NumberTheory.BSD.RADCOM.Coh
