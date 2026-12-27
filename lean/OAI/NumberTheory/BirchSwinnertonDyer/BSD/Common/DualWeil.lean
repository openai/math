module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BiextPt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid

variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]

/-- Weil pairing computed in a particular frame x. Valid when both base
points are n-torsion. -/
def weil (P : FrameGrid R A B) (n : ℕ) (x : P.E) : Rˣ :=
  P.ratio (P.h.mul n x) (P.h.zero (P.snd x)) /
    P.ratio (P.v.mul n x) (P.v.zero (P.fst x))

end FrameGrid

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing S]
variable {G H : GS R}

/-- Weil pairing; value outside n-torsion is junk. -/
def Biext.weil (P : Biext G H) (f : R →+* S) (n : ℕ)
    (a : G.pt f) (b : H.pt f) : Sˣ :=
  (P.obj f).weil n (P.pick a b)

variable {K : Type} [Field K]

/-- Weil pairing, with convention [n]_1 u / [n]_2 u as in P4
(taking the first input the point of the abelian variety, not dual).
Value outside n-torsion is junk. -/
def AV.weil (A : AV K) (f : K →+* S) (n : ℕ) : A.pt f → A.dual.pt f → Sˣ :=
  A.poincare.weil f n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
