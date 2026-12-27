module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.JoinDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.WeftJoin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.JoinMat.Euler

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common Polynomial
open scoped BSD.ModuleTop

namespace JoinMat

variable {K : Base p} {X Y : Word K} (m : JoinMat X Y)
include m

/-- Perfect-cube join arrow from X to Y (via m.inv).
One package, all parameters; coordinates need not be those
chosen in X and Y. -/
lemma glue (hx : ∀ i, Positive (X.V i)) (hy : ∀ i, Positive (Y.V i))
    (hyw : ∀ i, Weights (base p) (Y.V i) 1 1)
    (c : X.Coords) (d : Y.Coords) :
    Nonempty (JoinGlue c d) := by
  exact m.glue_impl hx hy hyw c d

variable {R : Type} [NormedField R] [NormedAlgebra ℚ_[p] R]

lemma prod_euler (ρ : K →ₐ[ℚ_[p]] R) (a : R) :
    ∏ i, aeval (X.factor ρ a i) (euler (X.V i)) =
      ∏ i, aeval (Y.factor ρ a i) (euler (Y.V i)) := by
  exact m.prod_euler_impl ρ a

lemma prod_euler_dual (ρ : K →ₐ[ℚ_[p]] R) (a : R) :
    ∏ i, aeval (X.factor ρ a i)⁻¹ (euler ((X.V i).tateDual p)) =
      ∏ i, aeval (Y.factor ρ a i)⁻¹ (euler ((Y.V i).tateDual p)) := by
  exact m.prod_euler_dual_impl ρ a

lemma sum_rank :
    ∑ i, Module.finrank ℚ_[p] (X.V i) = ∑ i, Module.finrank ℚ_[p] (Y.V i) := by
  exact m.sum_rank_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.JoinMat
