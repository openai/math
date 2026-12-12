module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag

/-!
# A formal detection condition

Cf. FormalFlags.Echoing etc. Here we formulate loss modulo an image
(in application the image of a logarithm of inertia). Detection asks
for information on a target object from operators passing a few of these
tests.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

variable {K I J : Type} [Field K] [Fintype I]

/-- Loss of H on F, modulo the range of N. -/
def LossMod (N : Matrix I I K) (F : ModuleFlag K I) (m : ℤ) (H : Matrix I I K) : Prop :=
  ∀ i, ∀ v ∈ F i, H *ᵥ v ∈ F (i-m) ⊔ N.mulVecLin.range

variable [CharZero K] [Fintype J] [DecidableEq J]

/-- Constant operators tested on all the formal flags; asks that each,
if it descends, acts as a scalar on the target.
(In application already F(0) and F(1) suffice.) -/
def Detects (N : Matrix I I K) (π : Matrix J I K) (F : K → ModuleFlag K⸨X⸩ I) (m : ℤ) : Prop :=
  ∀ (H : Matrix I I K) (D : Matrix J J K),
    H * N = 0 → π * H = D * π →
    (∀ c, LossMod (castL N) (F c) m (castL H)) →
    ∃ a : K, D = a • (1 : Matrix J J K)

def doubleX : K⸨X⸩ ≃ₐ[K] K⸨X⸩ :=
  LaurentSeries.rescaleEquiv (Units.mk0 (2 : K) (by norm_num))

/-- Compatible with doubling the parameter. -/
def Doubles (F : K → ModuleFlag K⸨X⸩ I) : Prop :=
  ∀ (c : K) (i : ℤ) (v : I → K⸨X⸩), (doubleX ∘ v) ∈ F (2*c) i ↔ v ∈ F c i

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
