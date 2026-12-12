import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.CategoryTheory.DG.DGModule.Generators

/-!
Opposites preserve cofibrations, trivial fibrations and Morita equivalences.
-/

/-! Opposite preserves cofibrations, thin maps and Morita equivalences. -/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

variable {A B : DG.DGCat}

lemma trivialFib_opp (f : A ⟶ B) : trivialFib DG.DGCat (opp.map f) ↔ trivialFib DG.DGCat f :=
  ⟨fun h => ⟨h.1, fun a b => h.2 b a⟩, fun h => ⟨h.1, fun a b => h.2 b a⟩⟩

lemma cof_opp (f : A ⟶ B) : cof DG.DGCat (opp.map f) ↔ cof DG.DGCat f := by
  let adj : opp ⊣ opp :=
    (CategoryTheory.Equivalence.mk opp opp oppSquare oppSquare.symm).toAdjunction
  have go : ∀ {X Y : DG.DGCat} (g : X ⟶ Y), cof DG.DGCat g → cof DG.DGCat (opp.map g) :=
    fun g hg _ _ p hp =>
      (adj.hasLiftingProperty_iff g p).mpr (hg _ ((trivialFib_opp _).mpr hp))
  refine ⟨fun h => ?_, go f⟩
  let e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk (opp.map (opp.map f)) :=
    Arrow.isoMk (oppSquare.app _) (oppSquare.app _) (oppSquare.hom.naturality f).symm
  exact ((cof DG.DGCat).arrow_mk_iso_iff e).mpr (go _ h)

lemma morita_opp (f : A ⟶ B) : MoritaEquivalence (opp.map f) ↔ MoritaEquivalence f :=
  and_congr ⟨fun h a b => h b a, fun h a b => h b a⟩ (splitGenerates_opp f)

lemma homotopicalOppMorita : Homotopical opp :=
  fun _ _ _ h => (morita_opp _).mpr h

end

end OAI.CategoryTheory.DG.DGCat
