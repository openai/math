module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero

/-! Source of the base slice identification. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

omit [R.World] [Finite I] [LinearOrder I] in
theorem clears_base : (S.grid 1 0).Clears 0 := by simp
omit [R.World] [Finite I] [LinearOrder I] in
theorem clears_base_inv : (S.grid 1 0)⁻¹.Clears 0 := by simp

noncomputable opaque baseSeed :
    {e : S.mat ≅ S.slice 1 0 //
      e.inv = (S.fixed 1 0).out0 S.clears_base ()} := by
  letI : Subsingleton (1 : Wrd I).ι := inferInstanceAs (Subsingleton Unit)
  exact ⟨(S.fixed 1 0).iso0 S.clears_base S.clears_base_inv (), rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
