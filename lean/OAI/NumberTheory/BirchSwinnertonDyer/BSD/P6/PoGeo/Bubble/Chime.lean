module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Tubes

/-!
# A complex compact-specialization map

Intermediate data between Compact and Cut. We take an invariant
linear map to complex cohomology, satisfying tube restriction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

open BSD.Plate BSD.Common.TruncPath BSD.Ad.Door
open Sing Matrix
open scoped BSD.Common.Analytic

variable {L : Latch} {n : ℕ} {F : Flower L (2*n)}
    {t : Tip L.U} {a : Arc t.base L.one} (S : Sky F t a)
    {b : BaseLeaf (2*n) L.K} {h : F.Splits b} {R : ℝ}
    (f : h.Flask R)

/-- A complex compact-specialization map, for testing the limit flag. -/
structure Chime where
  j : (S.ι → ℂ) →ₗ[ℂ] Betti ((U b.g).pt L.σ) ℂ
  deg (v) : (Betti ((U b.g).pt L.σ) ℂ).Deg (↑(2*n : ℕ)) (j v)
  inv (v) : j (S.seed.MC t.turn *ᵥ v) = j v
  restrict {τ : ℂ} (ht : t.floor < τ.im)
    {z : L.U} {p : Arc t.base z} (hp : t.mark τ = ⟨z, p⟩) (v) :
      bRes (f.tube.domain z) ℂ (j v) =
        bPull (f.u z).continuous ℂ ((S.basis ℂ p).eval v)

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
