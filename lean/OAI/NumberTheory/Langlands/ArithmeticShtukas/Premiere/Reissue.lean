module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Issue

/-!
# Reissuing under another donor

For our determinant construction with concrete parameters, at a
late date we will have agreement and trials. Hence not only can
we prescribe the triple by using the given split donor, we can
likewise use *any* split donor (prime outside S) with the
corresponding tariff. In particular we can use this when reading
the theorem with extra conditions on the donor: we are assured
of a simultaneous reading if several donors meet the criteria.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {w : Street g K L}

namespace Premiere

variable (p : Premiere w)

def atDonor (d : Donor K) (hd : d.p ∉ p.S) (split : g.SplitAt d) : Premiere w :=
  { p with d, hd, split }

lemma reissue {x : Estate w}
    (trials : x.Trials) (agree : x.Agrees p.S p.hS (Stage.last g.N_pos))
    (d : Donor K) (hd : d.p ∉ p.S) (split : g.SplitAt d) :
    (p.atDonor d hd split).triple x = p.triple x := by
  unfold triple atDonor
  dsimp only
  rw [Maker.edition_eq p.m (trials _ p.hS _ d hd),
    Maker.edition_eq p.m (trials _ p.hS _ p.d p.hd)]
  exact congrArg _ (agree d hd p.d p.hd _ p.m.short p.m.full)

end Premiere
end OAI.NumberTheory.Langlands.ArithmeticShtukas
