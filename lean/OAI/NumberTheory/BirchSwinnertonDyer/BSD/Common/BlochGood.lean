module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GoodAt

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerDet

/-!
# Local comparison at good primes, for Bloch coefficients

The Bloch extension of A and its markings have good reduction
(as coefficients) at every prime of good reduction for A. Also record
the crystalline Euler correction, which factors by A and the torus.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.AV

open Hodge

variable {A : AV ℚ} [A.BlochSetup] {p : Nat.Primes}

theorem G_goodAt (h : A.GoodAt (ratPlace p)) : A.G.cof.GoodAt p := by
  exact G_goodAtImpl h

theorem mark_goodAt (h : A.GoodAt (ratPlace p)) (i : A.MarkIdx) :
    (A.mark i).cof.GoodAt p := by
  exact mark_goodAtImpl h i

theorem G_det_cris (h : A.GoodAt (ratPlace p)) :
    LinearMap.det (1 - Cris.phi (base p) (A.G.cof.localRep p).V) =
    LinearMap.det (1 - Cris.phi (base p) ((GS.splitTorus ℚ (Fin A.rank)).cof.localRep p).V) *
    LinearMap.det (1 - Cris.phi (base p) (A.cof.localRep p).V) := by
  exact G_det_crisImpl h

end BSD.Common.AV

namespace BSD.Common.GS
open Hodge

theorem tor_det_cris (p : Nat.Primes) (n : ℕ) :
    LinearMap.det (1 - Cris.phi (base p) ((GS.splitTorus ℚ (Fin n)).cof.localRep p).V) =
    (1 - (p : ℚ_[p])⁻¹) ^ n := by
  exact correction_split p n

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
