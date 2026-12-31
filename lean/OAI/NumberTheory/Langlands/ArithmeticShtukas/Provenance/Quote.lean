module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Take
import OAI.NumberTheory.Langlands.PriceCuts

/-!
At the end of a salary path we want explicit recovery as a
scalar limit of endpoint values.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Lab CategoryTheory Filter Topology

variable {I ι : Type} {U : UFrame I} {L : Lab ι}

/-- A quote is a limit of fees on all representatives. -/
structure Quote (B : Catalog U L) (fee : ∀ i, (B.C i).Obj → ℂ)
    (X : B.book.C.Obj) (z : ℂ) : Prop where
  represented : ∃ x : B.bup.pre.Obj, Nonempty (B.bup.ob x ≅ X)
  tendsto : ∀ x : B.bup.pre.Obj, (B.bup.ob x ≅ X) →
    Tendsto (fun i => fee i (x.1 i)) U.f (𝓝 z)

variable {B : Catalog U L} {fee : ∀ i, (B.C i).Obj → ℂ}

lemma Quote.unique {X z w} (a : Quote B fee X z) (b : Quote B fee X w) : z = w := by
  obtain ⟨x,⟨e⟩⟩ := a.represented
  exact tendsto_nhds_unique (a.tendsto x e) (b.tendsto x e)

lemma quote_take [BookLaw] {d} (s : B.Stock d) (h : B.Cash fee)
    (X : B.book.C.Obj) :
    Quote B fee X (B.bup.take fee X) where
  represented := s.inPrint.valid.exists_rep X
  tendsto x e := by
    rw [← (h.take_isCharge s.inPrint).iso e]
    exact (h.summable s.inPrint).tendsto s.inPrint.valid x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
