module

public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.Space
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic

/-! Embedding theorem for perfect schemes. -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

class PerfectEmbedAPI : Prop where
  embed {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} [IsPerfect p X] {L : QC.Line X} (ha : Ample L)
    (hpfg : ∀ (A : CommAlgCat.{0} k) (i : Spec A ⟶ X), OpenImm i →
      ∃ s : Set A, s.Finite ∧ ∀ x : A, ∃ n : ℕ, x ^ p ^ n ∈ Algebra.adjoin k s) :
    ∃ n : ℕ, ∃ i : X ⟶ (ProjSpace (pt k) (Fin n)).perfection p, Immersion i

end OAI.NumberTheory.Langlands.AG
