module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Continuous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.AVDRep

/-!
# Special-fiber action on crystalline periods

Used to derive crystalline compatibility of Frobenius and endomorphisms
at good reduction. Supplied by the crystalline calculation (see Crystal).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.AV

open Hodge

/-- For good reduction over ℚ_p, the endomorphisms of the special fiber act on
crystalline periods, with the following properties:

* Frobenius endomorphism acts as inverse of crystalline Frobenius
  (our Vp is covariant).
* For endomorphisms over ℚ_p this agrees with functoriality.
* Valuation of the determinant on periods is bounded above by valuation
  of the scheme-theoretic order of the kernel, for any isogeny.
-/
theorem Good.exists_special_action {p : Nat.Primes} {A : AV ℚ_[p]} (h : A.Good) :
    ∃ ρ : End A.special →+* Module.End ℚ_[p] (Cris (base p) (A.VpRep p)),
      Cris.phi (base p) (A.VpRep p) * ρ A.special.frob = 1 ∧
      (∀ f : A.toGS ⟶ A.toGS, ∀ x,
        ρ (A.specialMap A f) x = Cris.map (base p) (f.onVpRep p) x) ∧
      ∀ f : A.special ⟶ A.special, f.IsIsogeny →
        ‖(Module.finrank (LocalRes ℚ_[p]) (GS.ker f).Func : ℚ_[p])‖ ≤ ‖LinearMap.det (ρ f)‖ := by
  exact Crystal.av_exists_special_action A h

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
