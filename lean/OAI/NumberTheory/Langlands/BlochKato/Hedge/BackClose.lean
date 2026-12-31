module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.TransverseAPI
import OAI.NumberTheory.Langlands.BlochKato.Hedge.Back
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

/-!
Closure for returning to slabs from trajectory certificates.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Sheets _root_.Filter

variable
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {B : Surface G} {F : Fam B.D} {R : Radar F} {M : F.Model}
    {S : Finset Nat.Primes} {m : S → Mesh} {X : Strips F m}

theorem slab_certificate
    (hf : F.Valid) (jet : R.JetLaws) (hm : M.Admissible)
    (h : Centers R M (trial X)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ L, L ≤ atTop →
      Tilt R M L c X ∧
      ∀ A d, Permit.Certificate R M (trial X) (panels X A) d →
        Certificate R M L c X A d := by
  let : F.Sound := ⟨hf⟩
  let := Closed.basic
  let := Closed.axis
  let := Closed.rr
  obtain ⟨c,hc,w⟩ := common_box h
  exact ⟨c,hc,fun _ deep => back jet hm deep h hc w⟩

end OAI.NumberTheory.Langlands.BlochKato.Hedge
