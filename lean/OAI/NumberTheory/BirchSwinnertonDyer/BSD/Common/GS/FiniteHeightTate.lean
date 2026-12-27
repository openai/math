module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeightDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.Pairing

/-!
# Integral Tate module and character theorem

For smooth separated models over p-adic integers,
when the generic and special fibers have finite height.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open Hodge IsLocalRing
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes} (K : Base p) (G : GS (LocalInt K))
  [G.IsSmooth] [G.Separated]
  (hg : (G.bc (algebraMap _ K)).FiniteHeight)
  (hs : (G.bc (residue _)).FiniteHeight)
include hg hs

theorem intTateResults : G.IntTateResults K := by
  exact BSD.Common.FiniteHeight.results K G hg hs

theorem intTate_height : ((G.bc (residue _)).tors p.val).finOrder =
    p.val ^ Module.finrank ℤ_[p] (G.intTate K) :=
  (G.intTateResults K hg hs).height

theorem intTate_char_exists (l : G.TateChar K) : Nonempty (G.CharPacket K l) :=
  let ⟨pair⟩ := (G.intTateResults K hg hs).pairing
  ⟨pair.packet l⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
