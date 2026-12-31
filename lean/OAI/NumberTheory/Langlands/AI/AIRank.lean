module

public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

public section

namespace OAI.NumberTheory.Langlands.AI

open scoped Ac

variable {C D : Ac} [Abel D] [Measured D] {F G : AF C D}

/-- Isomorphic functors agree on arrow ranks. -/
theorem rk_eq (e : AI F G) {X Y : C} (f : Mor X Y) :
    (len D).rk (F.map f) = (len D).rk (G.map f) := by
  rw [← (len D).rk_seq_monic _ (e.app Y).hom_isIso.monic, e.natural,
    (len D).rk_epic_seq (e.app X).hom_isIso.epic]

theorem len_eq (e : AI F G) (X : C) : len D (F X) = len D (G X) := by
  simpa only [AF.map_aid, Length.rk_aid] using e.rk_eq (aid X)

end OAI.NumberTheory.Langlands.AI
