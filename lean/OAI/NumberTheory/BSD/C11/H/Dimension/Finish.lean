module
public import OAI.NumberTheory.BSD.C11.H.Dimension.Gap
import OAI.NumberTheory.BSD.C11.H.Dimension.Triad
import OAI.NumberTheory.BSD.C06.Split.Slot

/-!
# Finish the dimension step

Also supplies the frame transport along tensor padding and
a monoidal link, using the corresponding cocycle results.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C11

namespace RotFrame

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol]
  {a : ℕ} {X : C.Obj} (f : RotFrame a X)

section
open Slot

private theorem slot {T} (p : Slot X T) :
    ∃ g : RotFrame a T, g.R = (p.tens p).label f.R ∧
      g.Y = p.label f.Y ∧ g.obs = (p.tens p).label f.obs := by
  have s := (p.label_spec f.Y).ac.support_mono
  refine ⟨{
    Y := p.label f.Y
    obs := (p.tens p).label f.obs
    compact := f.compact.of_isClosed_subset Measure.isClosed_support s
    indep := fun h => f.indep (s h)
    fst := ?_
    snd := ?_
  }, (p.tens p).map_label _ (show Measurable (fun r : Photo a => r.2.2) by fun_prop), rfl, rfl⟩
  · rw [map_label _ _ measurable_fst, f.fst, label_tens_left]
  · rw [map_label _ _ (show Measurable (fun r : Photo a => r.2.1) by fun_prop),
      f.snd, label_tens_right]

private theorem padding (S : C.Obj) :
    ∃ g : RotFrame a (X ⊗ₒ S), g.R = ((left X S).tens (left X S)).label f.R ∧
      g.Y = f.Y.left S ∧
      g.obs = (f.obs.left (S ⊗ₒ S)).iso (interchange X X S S) := by
  obtain ⟨g,r,u,v⟩ := f.slot (left X S)
  refine ⟨g,r,by rwa [← left_label],?_⟩
  rwa [← left_tens_left_label]
end

variable {D : Stage} [D.Full] [D.Tensor] [D.TensorVol]

private theorem link {Z : D.Obj} {F : AddFun C D} [F.Exact] [F.Monoidal] [F.Vol]
    (l : F.Link X Z) :
    ∃ g : RotFrame a Z, g.R = (l.tens l).label f.R ∧
      g.Y = l.label f.Y ∧ g.obs = (l.tens l).label f.obs := by
  have y := l.rel_label f.Y
  have v := (l.tens l).rel_label f.obs
  have s := y.push.ac.support_mono
  refine ⟨{
    Y := l.label f.Y
    obs := (l.tens l).label f.obs
    compact := f.compact.of_isClosed_subset Measure.isClosed_support s
    indep := fun h => f.indep (s h)
    fst := ?_
    snd := ?_
  }, ?_, rfl, rfl⟩
  · apply (v.map measurable_fst).unique
    rw [f.fst]
    exact y.left l
  · apply (v.map (show Measurable (fun r : Photo a => r.2.1) by fun_prop)).unique
    rw [f.snd]
    exact y.right l
  · exact (v.map (show Measurable (fun r : Photo a => r.2.2) by fun_prop)).unique
      ((l.tens l).rel_label _)

end RotFrame

section
variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol]

private theorem prod_dim : TapeLabels.ProductLaw C := by
  intro X α _ _ y
  exact y.mass_pair_left_right y

private theorem edge_dim : Triad.EdgeRestriction C := by
  intro α _ X Z i x y h
  exact ⟨h.edge23 i,h.edge13 i⟩
end

public theorem dimensionStep : DimensionStep where
  calibrate hx _ _ xs hq _ ht hc := Triad.calibrate edge_dim prod_dim hx xs hq ht hc
  pad f hf S := by
    obtain ⟨g,r,u,v⟩ := f.padding S
    exact ⟨g,r.symm ▸ hf.slot _,u,v⟩
  map f hf _ _ _ _ hs l := by
    obtain ⟨g,r,u,v⟩ := f.link l
    exact ⟨g,r.symm ▸ hs.link l hf,u,v⟩

end OAI.NumberTheory.BSD.C11
