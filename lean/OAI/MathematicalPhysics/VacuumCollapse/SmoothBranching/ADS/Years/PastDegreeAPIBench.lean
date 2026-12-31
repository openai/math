module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPISize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBoot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Three microlocal scores

Contract interpreting three scores from `Bench`, corresponding to

* unweighted coarse envelope for u,
* envelope for the pair x,
* front approximation at medium and hard frequency,

all tested on wide windows. See ADS ysetup and ydegree.
States the estimates themselves and the strict recovery criteria.
(In these criteria you can check the estimates one window at
a time with an arbitrary `i : HPane`; implicit uniformity.)
Membership in the requisite spaces is handled separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM Ultra

variable [Request] [Design]

section
variable [Moment] [Tempo] [Horizon]

def priceU (t : ℝ) : ℝ := mu t * P t ^ (D + 200)

theorem priceU_pos (t : ℝ) : 0 < priceU t :=
  mul_pos (mu_pos _) (pow_pos (P_pos _) _)

end

variable [Scene] [Pace] [Dial] [Fleet]
  [Vessel] [Bench] [Tow] [Aurora] [Action.Kit]

class BenchOK : Prop where
  boundU [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] :
    Ev (∀ i : Pane, wnorm 1 (Wide i rawU) ≤ priceU (mark i))
  boundX [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] :
    Ev (∀ i : Pane, W (mark i) * DNorm (Wide i pairX) ≤ N ^ eta)
  boundMedium [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] :
    Ev (∀ i : Pane, W (mark i) * DNorm (hicut medium (Wide i pairY)) ≤ N ^ (-eps))
  boundHard [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] :
    Ev (∀ i : Pane, W (mark i) *
      Front.X Action.opPath (wavePart (hicut hard (Wide i pairY))) ≤ N ^ (-1.5 * eps))
  strictU [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] :
    (∀ i : HPane, Ev (wnorm 1 (Wide i rawU) < priceU (mark i))) →
      Ev (uScore < 1)
  strictX [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] :
    (∀ i : HPane, Ev (W (mark i) * DNorm (Wide i pairX) < N ^ eta)) →
      Ev (xScore < 1)
  strictApprox [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] :
    (∀ i : HPane, Ev (W (mark i) * DNorm (hicut medium (Wide i pairY)) < N ^ (-eps))) →
    (∀ i : HPane, Ev (W (mark i) *
      Front.X Action.opPath (wavePart (hicut hard (Wide i pairY))) < N ^ (-1.5 * eps))) →
      Ev (approxScore < 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
