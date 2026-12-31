module

public import OAI.NumberTheory.Langlands.AG.RedCore
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.AG.ChowSupport

/-!
# Reduced and closed carriers of loci
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime]
variable {X Y : Space k}

namespace locus

def redMap (s : Set X.Pt) : (X.red s).space ⟶ locus s :=
  (X.onSet s).lift (X.red s).ι (fun x => red_subset x.property)

lemma redMap_incl (s : Set X.Pt) : redMap s ≫ incl s = (X.red s).ι := rfl

lemma perfect_redMap (s : Set X.Pt) : PerfectEquiv p (redMap s) := by
  intro A _
  have := isReduced_of_pfrob_bij p A
  exact ⟨fun _ _ h => Subtype.ext (congrArg ((incl s).app) h),
    fun ⟨x,h⟩ => ⟨⟨x,(mem_red_iff _).mpr h⟩,rfl⟩⟩

end locus

lemma ClosedImm.perfect_locus {f : X ⟶ Y} (h : ClosedImm f) {s}
    (e : Set.range (ptMap f) = s) :
    PerfectEquiv p (locus.lift f (t := s) (fun x => e ▸ show _ ∈ Set.range _ from ⟨x,rfl⟩)) := by
  obtain ⟨g,hg⟩ := h.exists_lift (reduced_red s) (Y.red s).ι
    ((range_red s).trans e.symm).subset
  have := h.mono
  intro A _
  refine ⟨fun _ _ h => app_injective f (congrArg Subtype.val h),fun y => ?_⟩
  obtain ⟨x,rfl⟩ := (locus.perfect_redMap p s A).2 y
  exact ⟨g.app x,Subtype.ext (show f.app (g.app x) = _ from by rw [← comp_app,hg];rfl)⟩

end OAI.NumberTheory.Langlands.AG
