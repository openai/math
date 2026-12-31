module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Tight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithBs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Specialize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn

/-!
# Bounded-slope full subcategories, and specialization of tight runs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open Arith
variable {R : Arith}

-- Marker for clients supplying this hypothesis.
theorem closed [Compatible R] : R.BsClosed := inferInstance

variable [R.BsClosed]

@[implicit_reducible] def generic (W : Set R.Place) : FullSub (R.boundCat W) where
  mem := Bundle.BoundedSlopes
  zero := BsClosed.zero
  add := BsClosed.bip

@[implicit_reducible] def fiber (v : R.Place) [v.Central] : FullSub v.L where
  mem := Bundle.BoundedSlopes
  zero := BsClosed.zero
  add := BsClosed.bip

instance (W : Set R.Place) : (generic W).MulClosed := ⟨BsClosed.tensor⟩
instance (W : Set R.Place) : (generic W).UnitClosed := ⟨BsClosed.unit⟩

variable [SlopeTensor R]

instance (v : R.Place) [v.Central] : (fiber v).MulClosed := ⟨BsClosed.tensor⟩
instance (v : R.Place) [v.Central] : (fiber v).UnitClosed := ⟨BsClosed.unit⟩

variable {W : Set R.Place} (v : W) [v.val.Central]

private abbrev stamp : Tensor.OnStamp (Tensor.stamp (generic W).cat) :=
  Tensor.onStamp (fiber v.val).cat

private def strict : Strict (generic W).cat (stamp v) where
  map {X Y} f := atPlace v (X := X.val) (Y := Y.val) f
  map_id _ := atPlace_id v _
  map_add := atPlace_add v
  map_seq := atPlace_seq v
  map_tensor := atPlace_tensor v
  map_assoc _ _ _ := atPlace_assoc v _ _ _
  map_braid _ _ := atPlace_braid v _ _
  map_lunit _ := atPlace_lunit v _
  map_runit _ := atPlace_runit v _

omit [R.BsClosed] [SlopeTensor R] in
private theorem same_place {X Y A B : R.boundCat W} {f : Mor X Y} {g : Mor A B} (h : Same f g) :
    Same (atPlace v f) (atPlace v g) := by cases h; exact .refl _

theorem Tight.spec {A B : Ports (R.boundCat W)} {f : Mor A.obj B.obj}
    (h : Tight (generic W) A B f) :
    Tight (fiber v.val) A B (atPlace v f) :=
  .of_small (project_ports _ _ h.source) (project_ports _ _ h.target) h.source h.target
    ((strict v).runs h.small) (same_place v (liftArrow_same _ _ _ _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
