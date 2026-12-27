module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Internal.Results


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice

open P3.Stars CategoryTheory Limits
universe v u

variable {ι : Type} {p : Aster ι Unit → Prop}
variable {C : Type u} [Category.{v} C]

variable [Preadditive C] {X : Slice p C} {l : X.Laws} {B : Base ι Unit}
variable {I : Finset ι} {r : ι} {s : Set (ι → ℝ)}

namespace Completion

/-- The bbox tower description on a sector (Hom-wise). -/
theorem tower_limit (F : Completion l) (dp : Domain B p)
    (t : Tower p I r) (hs : IsSector I s) (ht : Thick I r s t.test) :
    TowerLimit F t s := by
  exact Internal.tower_limit F dp t hs ht

/-- If all same-root shrinks are epic, each test evaluation from its
face is epic (assuming sequential limits preserve epis). -/
theorem eval_epi [HasLimitsOfShape ℕᵒᵖ C]
    [(lim (J := ℕᵒᵖ) (C := C)).PreservesEpimorphisms]
    (F : Completion l) (dp : Domain B p) (e : X.Epic)
    (a : Test p) (h : a.face = I) :
    Epi (F.eval a h.ge) := by
  exact Internal.eval_epi F dp e a h

/-- If shrinks are split epis, no exact limit hypothesis is needed. -/
theorem eval_split (F : Completion l) (dp : Domain B p) (e : X.Split)
    (a : Test p) (h : a.face = I) :
    IsSplitEpi (F.eval a h.ge) := by
  exact Internal.eval_split F dp e a h

end Completion
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
