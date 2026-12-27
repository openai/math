module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlobalDefs

/-!
# Artin reciprocity package
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]

local notation "μ" => Multiplicative (AddCircle (1 : ℚ))

/-- An idele class character matching an abelian Galois character. -/
structure ArtinLift (χ : GalAbs K →* μ) where
  loc (v : Place K) : v.Completionˣ →* μ
  range (v : Place K) : (loc v).range = (χ.comp v.loc.toMonoidHom).range
  norm (v : Place K) (x : v.Completionˣ) :
    loc v x = 1 ↔ NormFrom (χ.comp v.loc.toMonoidHom) x
  unram (v : FPlace K) : v.inertia ≤ χ.ker ↔
    ∀ x : v.Completionˣ, ‖(x : v.Completion)‖ = 1 → loc (.finite v) x = 1
  frob (v : FPlace K) (hv : v.inertia ≤ χ.ker) (x : v.Completionˣ) (m : ℤ)
    (hx : ‖(x : v.Completion)‖ ^ v.localDegree = (v.q : ℝ) ^ (-m)) :
    loc (.finite v) x = χ v.arithFrob ^ m
  support (x : Kˣ) :
    {v : Place K | loc v (Units.map (algebraMap K _).toMonoidHom x) ≠ 1}.Finite
  prod (x : Kˣ) :
    (∏ᶠ v : Place K, loc v (Units.map (algebraMap K _).toMonoidHom x)) = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
