module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.SectionsImpl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Blackboard.Sketch.Pins

open Common Filter

variable {O K : Type} [CommRing O] [Field K]
variable {n g : ℕ} {M : Sketch O n} (P : M.Pins g)

/-- Hilbert upper bound from the number of pins. -/
theorem exists_bounds (i : O →+* K) :
    ∃ c, M.Bounds i g P.r c := by
  exact exists_bounds_impl P i

/-- Jet interpolation over finite fields. Once the overhead k is sufficiently
large, columns of every length span. -/
theorem interpolate [Finite K] {I : Type} [Finite I]
    (i : O →+* K) (s : ℕ)
    (site : I → M.G.pt i) (hinj : Function.Injective site)
    (hp : ∀ t, ∃ a, stride s • site t = P.atPt i a)
    (z : M.G.pt i) (b : Fin n → K)
    (hb : ∀ t, M.Frame b (stride s • (site t + z))) :
    ∀ᶠ k in atTop, ∀ j : ℕ,
      Submodule.span K (Set.range fun w : Word n s k j => fun r : I × Idx g j =>
        MvPowerSeries.coeff r.2.val (P.taylor b w (site r.1 + z))) = ⊤ := by
  exact interpolate_impl P i s site hinj hp z b hb

end Blackboard.Sketch.Pins
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
