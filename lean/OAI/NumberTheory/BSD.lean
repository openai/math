module
public import OAI.NumberTheory.BSD.Assembly
public import OAI.NumberTheory.BSD.C16.EPS
import OAI.NumberTheory.EllipticRank
import OAI.NumberTheory.BSD.RADCOM

/-!
# Birch and Swinnerton-Dyer rank equality over ℚ

The independent rational points give the lower bound on rank.
`EllipticRank.upper` gives the upper bound for the same curve and L-function.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.BSD

/-- Independent rational points modulo torsion on the given curve,
from any lower bound on the order of vanishing. -/
public theorem independentPoints : PointsStatement :=
  RADCOM.independent

/-- Rank lower bound. -/
public theorem rankLowerBound : Lower :=
  fun E hE L hL m hm => (independentPoints E hE L hL m hm).le_rank

/-- Rank equality over ℚ. -/
public theorem main (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    (∃! L : ℂ → ℂ, EllipticRank.IsLFunction E L) ∧
    ∀ L : ℂ → ℂ, EllipticRank.IsLFunction E L →
      ∃ a : ℕ, analyticOrderAt L 1 = (a : ℕ∞) ∧
        EllipticRank.pointRank E = (a : Cardinal) :=
  of_bounds EllipticRank.upper rankLowerBound E hE

end OAI.NumberTheory.BSD
