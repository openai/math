module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Estimates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Height

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Final

/-!
# Quantitative chart estimates on all levels
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open BSD.Common P2

variable {O : Type} [CommRing O] {X : Surface} {M : Sketch O X.n}

lemma Bridge.estimates (B : Bridge X M) (P : M.Pins X.g) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (K : Level) (i : O →+* K) (hi : B.Compatible i),
        P.Estimates i (fun z => X.ht (B.image hi z)) D := by
  exact B.estimates_impl P

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
