module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Slices

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common
open scoped TensorProduct

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)
variable {R S : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]
  [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S] [CompleteSpace S]

/-- Family exponential at cyclotomic parameter zero. Negative connecting convention. -/
@[no_expose]
noncomputable def exp [IsModuleTopology ℚ_[p] V] [CompleteSpace R] (a : R) :
    R ⊗[ℚ_[p]] DR (base p) V →ₗ[R] (c.cube a 0).H1 := by
  exact c.ignite a

variable [IsModuleTopology ℚ_[p] V]

section

variable [CompleteSpace R]
lemma cubeMap_exp (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {a a'} (ha : σ a = a') (r : R) (x) :
    (c.cubeMap σ hσ ha (map_zero σ)).h1 (c.exp a (r ⊗ₜ x)) = c.exp a' (σ r ⊗ₜ x) := by
  exact c.cubeMap_ignite σ hσ ha r x

lemma exp_zero_of_mem_fil (a : R) (r : R) {x} (hx : x ∈ DR.fil (base p) V 0) :
    c.exp a (r ⊗ₜ x) = 0 := by
  exact c.ignite_zero_of_mem_fil a r hx

variable [Module.Finite ℚ_[p] R]

lemma ker_exp (h : DR.fil (base p) V 0 = ⊥) (a : R) (ha : IsUnit a) :
    Nonempty (LinearMap.ker (c.exp a) ≃ₗ[R]
      LinearMap.ker (1 - a • (Cris.phi (base p) V).baseChange R)) := by
  exact c.ker_ignite h a ha

end

-- Uniform API over complete coefficients.
lemma h0_positive [CompleteSpace R] [Module.Finite ℚ_[p] R]
    (h : DR.fil (base p) V 0 = ⊥) (a : R) (ha : IsUnit a) :
    Subsingleton (c.cube a 0).H0 := by
  exact c.h0_positive_impl h a ha

lemma h0_nonpos [CompleteSpace R] [Module.Finite ℚ_[p] R]
    (h : DR.fil (base p) V 0 = ⊤) (a : R) (ha : IsUnit a) :
    Nonempty ((c.cube a 0).H0 ≃ₗ[R]
      LinearMap.ker (1 - a • (Cris.phi (base p) V).baseChange R)) := by
  exact c.h0_nonpos_impl h a ha

lemma h0_subsingleton [CompleteSpace R] [Module.Finite ℚ_[p] R]
    (a : R) (ha : IsUnit a)
    (h : Subsingleton (LinearMap.ker (1 - a • (Cris.phi (base p) V).baseChange R))) :
    Subsingleton (c.cube a 0).H0 := by
  exact c.h0_subsingleton_impl a ha h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
