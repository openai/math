module

public import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic

import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.ScalarOp

/-!
# Scalar extension preserves tensor generation
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} [Field k] [Field l] {G : Type*} [Group G] {X Y : FRep k G}

theorem TensorGenerated.map (h : X.TensorGenerated Y) (σ : k →+* l) :
    (X.map σ).TensorGenerated (Y.map σ) := by
  induction h with
  | self => exact .self
  | one => exact .iso .one (map_one_iso _).symm
  | prod _ _ i j => exact (i.prod j).iso (map_prod_iso ..).symm
  | tensor _ _ i j => exact (i.tensor j).iso (map_tensor_iso ..).symm
  | dual _ i => exact i.dual.iso (map_dual_iso ..).symm
  | sub _ e i => exact i.sub (e.map σ)

variable (l) in
theorem TensorGenerated.baseChange [Algebra k l] (h : X.TensorGenerated Y) :
    (X.baseChange l).TensorGenerated (Y.baseChange l) := by
  simpa only [map_algebraMap] using h.map (algebraMap k l)

theorem map_mem_tensorClasses {y : Class k G} (hy : y ∈ X.tensorClasses) (σ : k →+* l) :
    y.map σ ∈ (X.map σ).tensorClasses :=
  cl_mem_tensorClasses.mpr (.map hy σ)

end OAI.NumberTheory.Langlands.FRep
