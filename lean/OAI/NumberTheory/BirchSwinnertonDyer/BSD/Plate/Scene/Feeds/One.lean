module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour

/-!
# Push with target in degree one
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
open Sing

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}

/-- Push to degree-one cohomology. -/
def pourOne (h : A.Feeds B t e f) (R : Type) [CommRing R] :
    Betti X R →ₗ[R] (Betti E R).slice 1 :=
  (h.pourL R).codRestrict ((Betti E R).sliceSubmodule R 1) (fun x => h.deg_pour x)

variable (h : A.Feeds B t e f) {R : Type} [CommRing R]

@[simp] theorem coe_pourOne (x : Betti X R) :
    (h.pourOne R x).val = h.pour R x := rfl

theorem pourOne_eq (R : Type) [CommRing R] :
    h.pourOne R = ((Betti E R).sliceProjLinear R 1).comp (h.pourL R) := by
  ext x
  exact (h.deg_pour x).eq.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
