module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}

namespace Tape

variable (T : Tape A) {X : A.C}

/-- Sections on a profile quotient (preimage in ambient generic tape with
coefficients). -/
def slotSection (w : ℝ) (p : Profile) (s : Cut X) : Cut (T.obj w ⊗ X) :=
  T.Γ w s ⊔ cylL (T.kernel w p) X

/-- Induced cut on a profile quotient: sweep sections back along
pin inclusions of the tape. We work above profile mass, so inclusions give
generic isomorphisms of the quotients as width increases. For core
coefficients the pullbacks increase in the following sense:
pulling first along one inclusion then along a second gives the composite
pullback, and further width increase at the top only enlarges the cut.
Thus all these sweeps are directed. -/
def sweep (w : ℝ) (p : Profile) (s : Cut X) : Cut (T.obj w ⊗ X) :=
  ⨆ (v : ℝ) (P : Pole) (_ : 0 ≤ P) (_ : P.IsPin) (_ : v = w + P.width),
    pullCut (T.incl w v P ▷ X) (T.slotSection v p s)

/-- Induced cut on a successive profile quotient (preimage under the
natural projection out of the smaller-profile kernel). -/
def induced (w : ℝ) (p q : Profile) (s : Cut X) : Cut (T.obj w ⊗ X) :=
  T.sweep w q s ⊓ cylL (T.kernel w p) X

end Tape
end BSD.P2

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith}

/-- Induced cut properties for regular profiles at any common level. -/
structure InducedOK (T : Tape A) (F : Level) {X : A.C}
    (w : ℝ) (p q : Profile) (s : Cut X) : Prop where
  lo : cylL (T.kernel w q) X ≤ T.induced w p q s
  hi : T.induced w p q s ≤ cylL (T.kernel w p) X
  sections : T.Γ w s ⊓ cylL (T.kernel w p) X ≤ T.induced w p q s
  rational : Rational (T.induced w p q s)
  rank : size (T.induced w p q s) =
    size (cylL (T.kernel w q) X) + (q.mu - p.mu) * size s
  degree : cutDeg (T.induced w p q s) = cutDeg (cylL (T.kernel w q) X) +
    (cutDeg (T.kernel w p) - cutDeg (T.kernel w q)) * size s +
    (q.nu - p.nu) * cutDeg s
  pull_radix (r : Nat.Primes) {v : ℝ} (hv : w ≤ v) :
    pullCut (T.radix r w v ▷ X) (T.induced v p q s) = T.induced w p q s
  join {r : Profile} (hr : r.Regular F) (pr : p ≤ r) (rq : r ≤ q) :
    sat (T.induced w p r s) =
      sat (T.induced w p q s) ⊔ sat (cylL (T.kernel w r) X)

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
