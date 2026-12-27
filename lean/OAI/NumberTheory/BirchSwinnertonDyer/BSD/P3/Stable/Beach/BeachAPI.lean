module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Coast.Harbor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl.Testing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl.Sequence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl.Cash

/-!
# Principal slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

open Common P4 Raw Formal _root_.HomologicalComplex HomologicalComplex
open scoped Formal.Lengths

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

open Push

namespace Beach

theorem tested (c : Child) :
    Tested (extend D M c).wide (Node.reach S) D.width := by
  exact Impl.tested D M c

theorem clear : (coast D M).Clear := by
  exact Impl.clear D M

theorem epi_inlet (a : Sky C S) : Epi (inlet D M a).arrow := by
  exact Impl.epi_inlet D M a

/-- The fixed-root principal data still surject onto the long stars. -/
theorem cash (a : Sky C S) :
    ∃ g : (guests C).obj ((X D M a).Y (Splaces ℚ S)) ⟶ (coast D M).Y.obj a,
      Epi g ∧ (small C S a.val → IsIso g) ∧
      ∀ v : SPlace ℚ S, (β D M v.val).app a ≫
        (guests C).map (component (X D M a) v) ≫ g =
          ((coast D M).arrow v).app a := by
  exact Impl.cash D M a

end Beach
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
