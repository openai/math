module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Socket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Shine

/-!
# Detection at actual local panels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet
open SharedCat Stars P4 Common Beacon

variable {C : Context} (D : Sheet C) {J : Finset ℝ}

abbrev insertLoc (S) (e : Insertion (Valid C) J) (M : FAb) (v : SPlace ℚ S) :
    D.insertions (.mero S) e M ⟶ D.insertions (.laur v.val) e M :=
  actLoc (D.sconce e M) S v

theorem top_loc (S) (e : Insertion (Valid C) J)
    (h : Plump D.width e) (M : FAb) (v : SPlace ℚ S) :
    Mono (HomologicalComplex.homologyMap ((cubeFr J).cochainMap (D.insertLoc S e M v)) J.card) := by
  exact (actCourse (D.sconce e M)).sees (D.shines e h M) S v

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
