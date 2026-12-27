module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Dry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Accessor

/-!
# Push and Poincaré pairing

Adjunction with compact pull in degree one. Arbitrary commutative
ring as coefficient pairing against module coefficients on input.
Pairing with integral coefficients suffices to detect.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
open Sing _root_.Topology Topology Filter

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {R : Type} [CommRing R]

namespace Feeds
variable (h : A.Feeds B t e f)
include h

variable [OpenLC E] -- Use `have := B.openLC` from [StageLC](../../Stage/StageLC.lean).

/-- Push is adjoint to compact pull in degree one. -/
theorem pdOver_pour [Module R M] (y : CompactBetti E R) (a : Betti X M) :
    B.orientation.pdOver R M y (h.pour M a) =
      A.orientation.pdOver R M (sip h.continuous h.tends R ((kι _ R).H y)) a := by
  rw [pour_eq_wet,wet_pd]

theorem pd_pour (y : CompactBetti E R) (a : Betti X R) :
    B.orientation.pd R y (h.pour R a) =
      A.orientation.pd R (sip h.continuous h.tends R ((kι _ R).H y)) a :=
  h.pdOver_pour ..

/-- Adjoint formula with test class in ordinary Betti of the compact target. -/
theorem classic_pour [CompactSpace E] (y : Betti E R) (a : Betti X R) :
    B.orientation.classic R (bCup E R y (h.pour R a)) =
      A.orientation.pd R (sip h.continuous h.tends R y) a := by
  rw [← B.orientation.pd_compactFull, pd_pour, kι_kFull_H]

end Feeds
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
