module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Grades
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Root batch weight
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications PIT


lemma weight_root {I : Type} (M : Machine I) (sx sy moon e rx ry : Batch M.N) :
    weight M (((sx.mul e).mul rx).mul ((sy.mul moon).mul ry)) =
      weight M (((sx.mul sy).mul moon).mul ((e.mul rx).mul ry)) := by
  funext i
  simp only [weight_mul]
  ac_rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
