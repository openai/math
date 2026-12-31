module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrowWatch
import OAI.NumberTheory.Langlands.AFBasic

/-! # Readings invariant under fitting squares -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac

variable {R : Arith}

private theorem push_info {X Y : R.C} (e : IsoA X Y) (U : Sb X) :
    Nonempty (IsoA (e.hom.push U).quot U.quot) := by
  refine ⟨(e.hom.push U).proj_epic.iso (e.inv_epic.seq U.proj_epic) ?_⟩
  rw [Sb.ker_proj,Mor.ker_seq,Sb.ker_proj,e.push_eq_pull]

variable {A B C D : R.Bundle} {f : Mor A.gen B.gen} {g : Mor C.gen D.gen}

public theorem Rat.square_obs (hf : A.Rat B f) (hg : C.Rat D g)
    (i : IsoA A.obj C.obj) (j : IsoA B.obj D.obj)
    (sq : A.map C i.hom ≫ₐ g = f ≫ₐ B.map D j.hom)
    (r : R.C → ℝ) (hr : ∀ {X Y}, IsoA X Y → r X = r Y) :
    C.obsDefect D r g = A.obsDefect B r f ∧ C.obsRank D r g = A.obsRank B r f := by
  obtain ⟨x,y⟩ := hf.square_eq hg i j sq
  constructor
  · rw [obsDefect,x,hr (push_info ..).some]; rfl
  · rw [obsRank,y,hr (push_info ..).some,hr j.symm]; rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
