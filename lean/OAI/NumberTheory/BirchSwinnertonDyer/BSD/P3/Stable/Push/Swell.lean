module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.Tide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.Wake
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Push.Fence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth.Late

/-!
# Motions throughout the sky
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

namespace Push

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S)) (v : Place ℚ)

theorem motion_full :
    (tide D M v).Motion (Node.reach S) D.width (budget M v).fee where
  tested := slot_tested D M v .b
  epic i t := (mark_test D M v i t).1
  draft i t := (mark_test D M v i t).2
  roof j := guarded D M v j
  late := (loss D M v).late

end Push
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
