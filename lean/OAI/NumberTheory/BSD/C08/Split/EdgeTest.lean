module

public import OAI.NumberTheory.BSD.C08.Slot.Families
public import OAI.NumberTheory.BSD.Prob.Label

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness ShaFiniteness.Stage

variable {C : Stage} [C.Tensor]

/-- Joint slots for vertices and for tests. -/
@[ext]
structure TestSlots (V W A : C.Obj) (ι κ : Type) where
  v : ι → Slot V A
  w : κ → Slot W A
  joint : Slot.Joint (Slot.sum v w)

variable {V W A : C.Obj} {ι κ : Type}
namespace TestSlots
variable (s : TestSlots V W A ι κ)

theorem joint_v : Slot.Joint s.v :=
  s.joint.unsum_left

theorem joint_w : Slot.Joint s.w :=
  s.joint.unsum_right

theorem supported_v (i : ι) : Slot.Supported (Slot.sum s.v s.w) {.inl i} (s.v i) :=
  Slot.supported_singleton _ _

theorem supported_w (k : κ) : Slot.Supported (Slot.sum s.v s.w) {.inr k} (s.w k) :=
  Slot.supported_singleton _ _

def edge (i j : ι) (k : κ) (h : i ≠ j) : Slot ((V ⊗ₒ V) ⊗ₒ W) A :=
  (s.joint_v.pair i j h).pair (s.w k)
    (s.joint ((s.supported_v i).pair (s.supported_v j) (by simpa using h)
      (s.joint_v.apart h)) (s.supported_w k) (by simp))

@[simp] theorem edge_comp_left (i j : ι) (k : κ) (h : i ≠ j) :
    (s.edge i j k h).comp (Slot.left _ _) = (s.v i).pair (s.v j) (s.joint_v.apart h) :=
  Slot.pair_comp_left ..

@[simp] theorem edge_comp_right (i j : ι) (k : κ) (h : i ≠ j) :
    (s.edge i j k h).comp (Slot.right _ _) = s.w k :=
  Slot.pair_comp_right ..

/-- Instantiate the edge test at a triple of indices in the given slots. -/
def read [C.Full] {K : Type} [MeasurableSpace K] [Nonempty K]
    (R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K) (i j : ι) (k : κ) (h : i ≠ j) :
    Label A.Cut K :=
  R.push (s.edge i j k h).cut

end TestSlots

variable [C.Full] {K : Type} [MeasurableSpace K] [Nonempty K]

/-- The commutation condition for reading the edge labels jointly. -/
def IsEdgeTest (R : Label ((V ⊗ₒ V) ⊗ₒ W).Cut K) : Prop :=
  ∀ ⦃A : C.Obj⦄, A.vol = 1 →
    ∀ ⦃ι κ : Type⦄ (s : TestSlots V W A ι κ)
      (i j : ι) (k : κ) (i' j' : ι) (k' : κ)
      (h : i ≠ j) (h' : i' ≠ j'), k ≠ k' →
      (s.read R i j k h).Comm (s.read R i' j' k' h')

end OAI.NumberTheory.BSD.C08.Split
