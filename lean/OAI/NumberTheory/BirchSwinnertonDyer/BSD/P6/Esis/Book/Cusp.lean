module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Flag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IntegralBox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Crown

/-!
## Flag criterion

For level D ≥ 4, degree t+1, signed forms:
if all periods over flag cycles vanish then the class
comes from compact supports.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

namespace Book

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X} (b : Book D t B)

lemma cusp [NeZero D] (hD : 4 ≤ D) (α : B.Form)
    (ha : ∀ x, B.Good α x) (da : B.d α = 0)
    (deg : B.Deg (t+1) α) (hs : b.Accent α)
    (hp : ∀ M, boxIntegral ((Room _).pull B.toStage (b.flag M) α) = 0) :
    ∃ g : B.Form, (∀ x, B.Good g x) ∧ B.Deg t g ∧ IsCompact (B.supp (α - B.d g)) := by
  exact SmoothPage.cusp b hD α ha da deg hs hp

end Book
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
