module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.UnitPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-! # Arrays preserve neutrality -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Packet

variable {R : Arith} {A : R.Bundle}

theorem Neutral.array (h : A.Neutral) (a : Mat) : (A.array a).Neutral := by
  let F := Mat.array h.inN
  let e := Mat.liftIso A.arrays (F.seq R.nIncl) (.refl _) a
  exact (R.neutral_ofN (F a)).of_iso (R.obj.iso e)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
