module

public import OAI.NumberTheory.BSD.C08.Slot.LabelDefs
public import OAI.NumberTheory.BSD.C11.C.Lift.DiagLabel
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Prob.Label.Map

/-!
# Labels from diagonal decompositions at slots
-/

public section

namespace OAI.NumberTheory.BSD.Diag
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α] [MeasurableSpace β]
variable {e : ι → X.End} {d : κ → X.End}

theorem label_ev (he : Diag e) (f : ι → α) {s : Set α} (h : MeasurableSet s) :
    (he.label f).ev s = ⨆ i, ⨆ _ : f i ∈ s, (e i).range := by
  rw [Label.blocks_ev _ _ h]
  rfl

theorem comm_label (he : Diag e) (hd : Diag d) (f : ι → α) (g : κ → β)
    (h : ∀ i j, Commute (e i) (d j)) :
    (he.label f).Comm (hd.label g) := by
  refine Label.comm_iff_proj.mpr ?_
  intro s t hs ht
  rw [label_proj _ _ hs, label_proj _ _ ht]
  unfold mask
  exact (he.commute_int _ fun i => (hd.commute_int _ (h i)).symm).symm

variable [C.Tensor]

theorem label_slot (he : Diag e) (p : Slot X Y) (f : ι → α) :
    p.label (he.label f) = (he.map p.end).label f := by
  have h : (he.label f).Push p.cut ((he.map p.end).label f) := by
    intro s hs
    rw [← Label.range_proj, ← Label.range_proj, p.cut_range, label_proj_map _ _ _ hs]
  exact h.eq_push'.symm

theorem push_label_slot [Nonempty α] (he : Diag e) (p : Slot X Y) (f : ι → α) :
    (he.label f).push p.cut = (he.map p.end).label f :=
  label_slot ..

end OAI.NumberTheory.BSD.Diag
