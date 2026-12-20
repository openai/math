module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Nonarchimedean rings and radii

In a quotient the norm of the unit may drop. We impose the inequality
`‖1‖ ≤ 1` on bundled Banach rings and recover equality for nontrivial rings.
The value group condition `AllRadii` records the existence of elements of
every strictly positive norm.
-/

public section

namespace OAI.Analysis.Nonarchimedean

/-- The inequality version of `NormOneClass`: useful in arbitrary quotients. -/
class NormOneLeOne (R : Type*) [Norm R] [One R] : Prop where
  norm_one_le : ‖(1 : R)‖ ≤ 1

export NormOneLeOne (norm_one_le)

instance (priority := low) NormOneLeOne.ofNormOneClass (R : Type*) [Norm R] [One R] [NormOneClass R] :
    NormOneLeOne R := ⟨norm_one.le⟩

theorem NormOneLeOne.toNormOneClass (R : Type*) [NormedRing R] [NormOneLeOne R] [Nontrivial R] :
    NormOneClass R := ⟨norm_one_le.antisymm (one_le_norm_one R)⟩

/-- All positive real numbers occur as radii. -/
class AllRadii (R : Type*) [Norm R] : Prop where
  exists_norm_eq (r : ℝ) (hr : 0 < r) : ∃ x : R, ‖x‖ = r

/-- A positive real radius. -/
abbrev Radius := {x : ℝ // 0 < x}

universe u

/-- A bundled complete ultrametric normed commutative ring with `‖1‖ ≤ 1`. -/
structure BanachRing where
  carrier : Type u
  [normedCommRing : NormedCommRing carrier]
  [complete : CompleteSpace carrier]
  [ultrametric : IsUltrametricDist carrier]
  [normOneLeOne : NormOneLeOne carrier]

attribute [instance] BanachRing.normedCommRing BanachRing.complete
    BanachRing.ultrametric BanachRing.normOneLeOne

instance : CoeSort BanachRing (Type u) := ⟨BanachRing.carrier⟩

attribute [coe] BanachRing.carrier

initialize_simps_projections BanachRing (-normedCommRing)

/-- Bundle a ring as an object of `BanachRing`. -/
abbrev BanachRing.of (R : Type*) [NormedCommRing R] [CompleteSpace R] [IsUltrametricDist R]
    [NormOneLeOne R] : BanachRing := ⟨R⟩

theorem BanachRing.coe_of (R : Type u) [NormedCommRing R] [CompleteSpace R] [IsUltrametricDist R]
    [NormOneLeOne R] : (BanachRing.of R : Type u) = R := rfl

theorem BanachRing.of_coe (P : BanachRing) : BanachRing.of P = P := rfl

end OAI.Analysis.Nonarchimedean
