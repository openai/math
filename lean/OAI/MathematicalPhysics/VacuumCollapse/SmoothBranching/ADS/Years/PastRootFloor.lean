module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth

/-!
# Regularity at the coarse bootstrap and below the leakage floor

Following ADS Y setup, we need base regularity even where the weight
effectively switches off. The following contract says:

* At the coarse stage of the bootstrap, the pair is aligned (real,
  reflecting, TT wave component in the cone). There are conormal
  bounds on the fields. There is a global cap on the local norm of the
  pair, and the pair is negligible away from the active time interval.
* Below the leakage floor and where the weight is significant,
  one can also work with local representatives in the bootstrapped
  bandwidth, with further derivative bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

open Ultra RM

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet]
  [Vessel] [Bench] [Cargo] [Tow] [Action.Kit] [Null.Tie]

section
variable [Voyage] [Shot] [Span]

/-- Basic properties and regularity of the fields. -/
structure Manifest : Prop where
  v : Ev (rawV = tied rawU)
  x : Ev (pairX = extractPair rawU)
  inject : Ev (injectPair pairX = rawU)
  aligned : Ev (Aligned 0.01 pairX)
  motifV : Motif D rawV
  motifU : Motif D rawU
  motifX : Motif D pairX
  wideV (i : HPane) :
    MotifOver (D - 1) faint (mu (mark i) * P (mark i) ^ (D + 120)) (Wide i rawV)
  wideU (i : HPane) :
    MotifOver (D - 1) faint (mu (mark i) * P (mark i) ^ (D + 120)) (Wide i rawU)
  wideX (i : HPane) :
    MotifOver (D - 1) faint (mu (mark i) * P (mark i) ^ (D + 120)) (Wide i pairX)
  cap (i : HPane) :
    DNorm (Wide i pairX) ≲[faint] amp (mark i) * N ^ eta
  inactive (i : HPane) (hi : Ev (mark i ∉ Set.Icc (-1.5 * L) (tT + 2.5 * L))) :
    Moot (Wide i pairX)

/-- A local representative of the pair with regularity and structure. -/
structure Representative (i : HPane) (xr : Hy RunField) : Prop where
  moot : Moot (xr - Wide i pairX)
  err : DNorm (xr - Wide i pairX) ≺[coarse] 1
  around : Around xr i
  bw : Leak.Bw (Leak.bootL (mark i)) (Leak.bootP (mark i)) xr
  aligned : Ev (Aligned 0.04 xr)
  cap : DNorm xr ≲[faint] amp (mark i) * N ^ eta
  agree : Agree (tied (injectPair xr)) rawV i
  tied_bound (k : ℕ) (hk : k ≤ D + 2) :
    MotifOver k faint (amp (mark i) * P (mark i) ^ (k + 30))
      (tied (injectPair xr))

end

class FloorAPI : Prop where
  manifest [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] :
    Manifest
  representative [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Sealed]
      (i : HPane) (hi : 1 ≲[coarse] W (mark i)) :
    ∃ xr, Representative i xr

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
