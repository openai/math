module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

/-- B_dR^+/t^n as Banach algebra, with gauge norm for the lattice given by A_inf. -/
structure JetModel (p : Nat.Primes) (n : ℕ) where
  J : Type
  [ring : NormedCommRing J]
  [alg : Algebra (BDRPlus p) J]
  surj : Function.Surjective (algebraMap (BDRPlus p) J)
  eq_zero (x : BDRPlus p) : algebraMap _ J x = 0 ↔ BDRPlus.t p ^ n ∣ x
  norm_scalar (x : ℚ_[p]) (y : J) :
    ‖algebraMap _ J (algebraMap _ (BDRPlus p) x) * y‖ = ‖x‖ * ‖y‖
  unitBall (x : J) :
    ‖x‖ ≤ 1 ↔ ∃ y : AInf p, algebraMap _ J (algebraMap _ (BDRPlus p) y) = x
  norm_mem (x : J) : ∃ y : ℚ_[p], ‖x‖ = ‖y‖
  continuous_ainf :
    Continuous (fun x : AInf p => algebraMap _ J (algebraMap _ (BDRPlus p) x))
  [ultra : IsUltrametricDist J]
  [complete : CompleteSpace J]
  [gal : MulSemiringAction (Gp p) J]
  [continuous : ContinuousSMul (Gp p) J]
  [isometric : IsIsometricSMul (Gp p) J]
  algebraMap_smul (g : Gp p) (x : BDRPlus p) :
    algebraMap _ J (g • x) = g • algebraMap _ J x

attribute [instance] JetModel.ring JetModel.alg JetModel.ultra JetModel.complete
  JetModel.gal JetModel.continuous JetModel.isometric

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
