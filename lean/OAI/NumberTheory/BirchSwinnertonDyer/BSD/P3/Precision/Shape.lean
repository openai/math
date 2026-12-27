module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan

/-!
# Feasible output body
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory


namespace BSD.P3.Precision
open Probe Probe.RAb Vol

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {X Y W : Ban 𝕜 P}

/-- Outputs `o x` for x in the unit ball satisfying `f x = 0`
to tolerance r (with existential quantification inside the site).
No thickening is included. -/
def feasible (o : X ⟶ W) (f : X ⟶ Y) (r : ℝ) : W.obj.Part :=
  (X.ball 1 ⊓ (Y.ball r).preimage f.hom).image o.hom

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
