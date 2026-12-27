module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Internal.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.FastPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet
public import OAI.NumberTheory.BirchSwinnertonDyer.RelativeTorsion

/-!
# Agreement of dyadic torsion with Haar in the finite case
-/

public section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Dyad
open Vol Paired

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

theorem τ_eq_haar (X : Pair (Ban 𝕜 P) (ZMod 2))
    (lanes : ∀ i, (X.R i).Finite) (h : Acyclic X) :
    τ X = (haarDet P).rel (X.map (Ban.forget 𝕜 P)) := by
  exact Internal.τ_eq_haar X lanes h

end BSD.P3.Dyad

end OAI.NumberTheory.BirchSwinnertonDyer
