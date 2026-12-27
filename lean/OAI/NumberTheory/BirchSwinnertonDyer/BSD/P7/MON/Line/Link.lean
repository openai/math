module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois

/-!
# Arithmetic reciprocity convention

Local conditions as in `ArtinLift`, now for characters of the ideles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]
variable {G : Type*} [CommGroup G]

open CFT

/-- Unramified at the place. -/
def Calm (A : Ide K →* G) (v : FPlace K) : Prop :=
  ∀ x : v.Completionˣ, ‖(x : v.Completion)‖ = 1 → A (inject (.finite v) x) = 1

def TrivialOnPrincipal (A : Ide K →* G) : Prop :=
  ∀ x, A (principal K x) = 1

/-- Local compatibility. -/
structure Linked (θ : GalAbs K →* G) (A : Ide K →* G) : Prop where
  unram (v : FPlace K) : v.inertia ≤ θ.ker ↔ Calm A v
  frob (v : FPlace K) (hv : v.inertia ≤ θ.ker) (x : v.Completionˣ) (m : ℤ)
    (hx : ‖(x : v.Completion)‖ ^ v.localDegree = (v.q : ℝ) ^ (-m)) :
    A (inject (.finite v) x) = θ v.arithFrob ^ m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
