module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly.HeatProof.GaussianImpl

/-!
# Gaussianity of a warm assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly

open _root_.CategoryTheory CategoryTheory Limits Opposite MonoidalCategory
open H2 P2.Gauss Approx SharedCat

variable {P : H2.Places} {R : Rig} {S : HSystem P R} (a : Assembly S) {l : Set Law}
  (h : Warm l) (g : ∀ L ∈ l, S.gen.Obeys L)


include h g

theorem hasLinear : Nonempty (Linear ℚ a.G) := by
  exact HeatProof.hasLinear a h g

@[instance_reducible] def linear : Linear ℚ a.G := (a.hasLinear h g).some

theorem gaussian [Linear ℚ a.G] : Gaussian a.G := by
  exact HeatProof.gaussian a h g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Assembly
