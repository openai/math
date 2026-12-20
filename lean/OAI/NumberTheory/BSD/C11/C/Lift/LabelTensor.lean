module

public import OAI.NumberTheory.BSD.C08.Slot.LabelDefs
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
public import OAI.NumberTheory.BSD.Prob.Label.Proj
public import OAI.NumberTheory.BSD.Prob.Label.Joint
public import OAI.NumberTheory.BSD.Cat.Grid.NCut
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.MeasureTheory.Constructions.Pi
import OAI.NumberTheory.BSD.Cat.Grid.NCutFlat
import OAI.NumberTheory.BSD.C08.Slot.Label
import OAI.NumberTheory.BSD.C08.Slot.NAction
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Tensor products of labels

By cylinder slots, a family of labels has a joint label on the tensor.
On rectangles its projector is determined by the factor projectors and
its mass is the product.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Label

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR MeasureTheory

variable {C : Stage} [C.Full] {ι : Type*} {X : ι → C.Obj}

set_option backward.isDefEq.respectTransparency false in
lemma proj_biInter_finset {Y : C.Obj} {T : Type*} [MeasurableSpace T]
    (x : Label Y.Cut T) (I : Finset ι) (s : ι → Set T) (hs : ∀ i, MeasurableSet (s i)) :
    x.proj (⋂ i ∈ I, s i) = I.noncommProd (fun i => x.proj (s i))
      (fun _ _ _ _ _ => (x.cell_comm ..).commute) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.noncommProd_insert_of_notMem' _ _ _ _ hi, Finset.set_biInter_insert,
      Set.inter_comm, x.proj_inter (hs _), ih]

variable [C.Tensor] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (x : ∀ i, Label (X i).Cut (α i))

section
variable [Finite ι]

/-- Product of labels on tensor factors. -/
def tensor : Label (Obj.tensor X).Cut (∀ i, α i) :=
  joint (fun i => (Slot.single X i).label (x i))

variable [C.TensorVol]

lemma compatible_single : Compatible (fun i => (Slot.single X i).label (x i)) :=
  compatible_iff_pairwise.mpr (fun _ _ h => ((Slot.joint_single X).apart h).comm_label _ _)

variable [∀ i, StandardBorelSpace (α i)]

lemma isJoint_tensor : (tensor x).IsJoint (fun i => (Slot.single X i).label (x i)) :=
  (compatible_single x).isJoint

lemma tensor_eval (i) : (tensor x).map (fun a => a i) = (Slot.single X i).label (x i) :=
  (isJoint_tensor x).eval i

lemma proj_tensor_pi (s : ∀ i, Set (α i)) (hs : ∀ i, MeasurableSet (s i)) :
    (tensor x).proj (Set.univ.pi s) = Hom.tensor (fun i => (x i).proj (s i)) := by
  let := Fintype.ofFinite ι
  let e (i) := (fun a : ∀ i, α i => a i)
  have hp : Set.univ.pi s = ⋂ i ∈ Finset.univ, e i ⁻¹' s i := by ext; simp [e, Set.mem_pi]
  rw [hp, (tensor x).proj_biInter_finset _ _ (fun i => measurable_pi_apply i (hs i)),
    Slot.tensor_eq_prod]
  refine Finset.noncommProd_congr rfl (fun i _ => ?_) _
  rw [← Slot.proj_label, ← tensor_eval, proj, proj]
  rw [cell_map _ (measurable_pi_apply _) (hs _)]

lemma ev_tensor_pi (s : ∀ i, Set (α i)) (hs : ∀ i, MeasurableSet (s i)) :
    (tensor x).ev (Set.univ.pi s) = Cut.tensor (fun i => (x i).ev (s i)) := by
  rw [← range_proj, proj_tensor_pi x s hs, Hom.range_tensor]
  simp only [range_proj]

end

lemma mass_tensor [C.TensorVol] [Fintype ι] [∀ i, StandardBorelSpace (α i)] :
    (tensor x).mass = Measure.pi (fun i => (x i).mass) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [← ofReal_len_ev, ev_tensor_pi x s hs, Cut.len_tensor,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => len_nonneg _)]
  simp only [ofReal_len_ev]

end OAI.NumberTheory.BSD.Label
