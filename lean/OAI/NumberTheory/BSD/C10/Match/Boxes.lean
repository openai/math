module

public import OAI.NumberTheory.BSD.C10.Match.BoxTensor
public import OAI.NumberTheory.BSD.C08.Slot.Nary
import OAI.NumberTheory.BSD.C08.Slot.NCut

/-!
# Boxing independent spans

Boxing cylinders at joint slots agrees with tensoring and applying the
joined slot. Inputs may be given clipped. This allows flattening an outer
box of independent inner boxes without further independence conditions
within the inner boxes.
-/

public section
namespace OAI.NumberTheory.BSD.C10.Span
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Full] [Slot.Core C]
variable {ι : Type*} {X : ι → C.Obj} {A : C.Obj} {p : ∀ i, Slot (X i) A}

theorem tensor_eq_box [Finite ι] (s : ∀ i, Span (X i)) :
    tensor s = box (fun i => (s i).cyl (Slot.single X i)) := by
  rw [tensor_eq_clip, Slot.crossMany_eq_iSup, Slot.tensor_eq_iInf]
  rfl

theorem box_eq_tensor_cyl [Finite ι] (hp : Slot.Joint p) (s : ∀ i, Span (X i)) :
    box (fun i => (s i).cyl (p i)) = (tensor s).cyl (Slot.join p hp) := by
  rw [tensor_eq_box, cyl_box]
  simp only [← cyl_comp, Slot.join_comp_single]

theorem vol_box [Fintype ι] (hp : Slot.Joint p) (hv : ∀ i, (X i).vol = 1)
    (s : ∀ i, Span (X i)) :
    (box (fun i => (s i).cyl (p i))).obj.vol = (∏ i, (s i).obj.vol) * A.vol := by
  rw [box_eq_tensor_cyl hp, vol_cyl_of_one, vol_tensor]
  simp [Obj.vol_tensor, hv]


variable [Finite ι]

theorem box_cyl_clip (hp : Slot.Joint p) (k t : ∀ i, (X i).Cut) :
    box (fun i => (clip (k i) (t i)).cyl (p i)) =
      clip (⨆ i, (p i).cut (k i)) (⨅ i, (p i).cut (t i)) := by
  rw [box_eq_tensor_cyl hp, tensor_clip, cyl_clip,
    Slot.join_cut_crossMany, Slot.join_cut_tensor]

theorem box_sigma {κ : ι → Type*} (hp : Slot.Joint p) (s : ∀ i, κ i → Span (X i)) :
    box (fun i => (box (s i)).cyl (p i)) =
      box (fun a : Sigma κ => (s a.1 a.2).cyl (p a.1)) := by
  simp_rw [box_clip (s _)]
  rw [box_cyl_clip hp, box_clip, iSup_sigma, iInf_sigma]
  simp only [Slot.cut_iSup, Slot.cut_iInf, cyl_lo, cyl_hi]

theorem box_prod {κ : Type*} (hp : Slot.Joint p) (s : ∀ i, κ → Span (X i)) :
    box (fun i => (box (s i)).cyl (p i)) =
      box (fun a : ι × κ => (s a.1 a.2).cyl (p a.1)) := by
  rw [box_sigma hp s]
  exact box_congr (Equiv.sigmaEquivProd ι κ) fun _ => rfl

end OAI.NumberTheory.BSD.C10.Span
