module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEH
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiff

/-!
# PolyRel support for currents and acceleration
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

section
open scoped PolyRel.Tactic

variable {X R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (P : PolyRel X R S)

polyweights Raw.deltaGamma a d b [-a, a+d, b, b+d] : -a+b+d
polyweights Raw.ehFlux a d b [-a, a+d, b, b+d] : -2*a+b+d

polyweights Raw.ehFluxVariation a d b c [-a, a+d, b, b+d, c, c+d] : -3*a+b+c+d := by
  delta Raw.ehFluxVariation withU
  polyrel

polyweights Raw.ehCurrent a d b c [-a, a+d, b, b+d, c, c+d] : -3*a+b+c+d
polyweights Raw.physCurrent a d b c [a, -a, a+d, d, b, b+d, c, c+d] : -3*a+b+c+d

polyweights Raw.stressToF a b c [a, -a, b, c] : b+c
polyweights Raw.FToStress a b [a, -a, b] : -a+b

set_option backward.isDefEq.respectTransparency.types false in
polyweights Raw.dStressToF a b c [a, -a, a, b, c] : b+c := by
  -- normalizer variation, using withR with general inverse weight
  delta Raw.dStressToF withU withR
  polyrel
  constructor <;> simp only [TrivSqZeroExt.fst, TrivSqZeroExt.snd] <;> polyrel

end

variable {X : Type*} {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
variable (P : PolyRel X R S)

polyweights Raw.deltaB d b c [0, 0, d, b, b+d, c, c+d] : b+c+d

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
