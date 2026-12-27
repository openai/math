module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Functors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Archimedean VP comparison

The virtual category is an equivalent presentation of the Archimedean
category without precision ideal. Forgetting concrete presentation is
strictly compatible with reindexing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
open CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] {W : C} {I J : Type}

/-- Corresponding Archimedean setting for a budget and support. -/
abbrev ofBudget (b : Budget I) (S : I → Subring (End W)) : Arch W I where
  u := b.v
  S := S
  T := b.T

variable (A : Arch W I)

abbrev budget : Budget I := ⟨A.u, A.T⟩

variable [CostCat C]

theorem trivialization :
    (archPlot W).Trivialization A.budget A.S A.exact.ctrl :=
  ⟨⟨fun h => ⟨⟨h.row, h.col, h.wt⟩, h.mem⟩,
    fun h => ⟨h.1.row, h.1.col, h.2, h.1.tame⟩⟩⟩

abbrev Virtual := VP (archPlot W) A.budget A.S

abbrev forget : A.exact.Cat ⥤ A.Virtual := A.trivialization.forget
abbrev realize : A.Virtual ⥤ A.exact.Cat := A.trivialization.realize

variable (B : Arch W J) (r : J → I)

theorem changeBudget (h : (A.budget.comp r).Le B.budget)
    (s : ∀ j, A.S (r j) ≤ B.S j) :
    Reindex A.exact.ctrl r B.exact.ctrl :=
  (A.exact.rePull r).trans <|
    (A.exact.pull r).weakenScaled B.exact h.rel h.scaleRatio' h.scaleRatio s (by simp)

theorem forget_pull (h : (A.budget.comp r).Le B.budget)
    (s : ∀ j, A.S (r j) ≤ B.S j) :
    (A.changeBudget B r h s).functor ⋙ B.forget = A.forget ⋙ VP.pull r h s := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
