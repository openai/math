module
public import OAI.NumberTheory.BSD.Cat.Grid.NCutFlat
public import OAI.NumberTheory.BSD.Cat.NCyl
public import OAI.NumberTheory.BSD.Cat.NaryLink

/-!
# Transfer of n-ary boxes and crosses along monoidal functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj Function

variable {C D : Stage} {F : AddFun C D}

private theorem kerOfSurjective [F.RExact]
    {X Y : C.Obj} {x y : D.Obj} {l : F.Link X x} {m : F.Link Y y}
    {f : X ⟶ₒ Y} {g : x ⟶ₒ y}
    (h : l.relHom m f g) (hf : Surjective f) : l.relCut f.ker g.ker :=
  let k := F.root f.ker.sub
  (l.cut_eq_map_incl k).trans
    ((k.rel_map l f.ker.incl).rexact h ⟨f.lexact_ker.exact,hf⟩).exact.range

variable [C.Tensor] [D.Tensor] [F.Monoidal]
variable {ι : Type*} [Finite ι]
  {X : ι → C.Obj} {x : ι → D.Obj} {l : ∀ i, F.Link (X i) (x i)}
  {U : ∀ i, (X i).Cut} {u : ∀ i, (x i).Cut}
  (h : ∀ i, (l i).relCut (U i) (u i))

namespace Link

omit [C.Tensor] [F.Monoidal] in
private theorem boxCut_eq_range
    (l : ∀ i, F.Link (X i) (x i)) (U : ∀ i, (X i).Cut) :
    Cut.tensor (fun i => (l i).cut (U i)) =
      (Hom.tensor fun i => (F.root _).map (l i) (U i).incl).range := by
  rw [Hom.range_tensor]
  exact congrArg Cut.tensor (funext fun i => (l i).cut_eq_map_incl _)

theorem tensor_le_cut_tensor
    (l : ∀ i, F.Link (X i) (x i)) (U : ∀ i, (X i).Cut) :
    Cut.tensor (fun i => (l i).cut (U i)) ≤ (Link.tensor l).cut (Cut.tensor U) := by
  rw [boxCut_eq_range]
  exact (relHom.tensor fun i => (F.root _).rel_map (l i) (U i).incl).range_le
    ((Link.tensor l).rel_cut _) le_rfl

include h in
theorem relCut.tensor_of_injective
    (hi : Injective (Hom.tensor fun i => (U i).incl)) :
    (Link.tensor l).relCut (Cut.tensor U) (Cut.tensor u) := by
  rw [← funext (fun i => (h i).eq), boxCut_eq_range]
  exact (relHom.tensor fun i => (F.root _).rel_map (l i) (U i).incl).range_of_injective hi

include h in
theorem relCut.tensor_of_flat [C.TensorFlat] :
    (Link.tensor l).relCut (Cut.tensor U) (Cut.tensor u) :=
  tensor_of_injective h (Cut.tensor_incl_injective U)

variable [F.RExact]

include h in
@[xfer] theorem relCut.tensor :
    (Link.tensor l).relCut (Cut.tensor U) (Cut.tensor u) := by
  rw [← funext (fun i => (h i).eq), boxCut_eq_range]
  exact (relHom.tensor fun i => (F.root _).rel_map (l i) (U i).incl).range

include h in
@[xfer] theorem relCut.crossMany :
    (Link.tensor l).relCut (Cut.crossMany U) (Cut.crossMany u) :=
  kerOfSurjective (relHom.tensor fun i => (l i).rel_proj (h i))
    (Hom.tensor_surjective fun i => (U i).proj_surjective)

@[xfer] theorem rel_cyl
    (l : ∀ i, F.Link (X i) (x i)) (i : ι) {V : (X i).Cut} {v : (x i).Cut}
    (hv : (l i).relCut V v) :
    (Link.tensor l).relCut (cyl X i V) (cyl x i v) := by
  classical
  apply relCut.tensor
  intro j
  by_cases e : j = i
  · subst j
    simpa
  · rw [update_of_ne e, update_of_ne e]
    exact (l j).rel_top

@[simp] theorem cut_tensor
    (l : ∀ i, F.Link (X i) (x i)) (U : ∀ i, (X i).Cut) :
    (Link.tensor l).cut (Cut.tensor U) = Cut.tensor fun i => (l i).cut (U i) :=
  relCut.tensor fun i => (l i).rel_cut (U i)

@[simp] theorem cut_crossMany
    (l : ∀ i, F.Link (X i) (x i)) (U : ∀ i, (X i).Cut) :
    (Link.tensor l).cut (Cut.crossMany U) = Cut.crossMany fun i => (l i).cut (U i) :=
  relCut.crossMany fun i => (l i).rel_cut (U i)

@[simp] theorem cut_cyl
    (l : ∀ i, F.Link (X i) (x i)) (i : ι) (V : (X i).Cut) :
    (Link.tensor l).cut (cyl X i V) = cyl x i ((l i).cut V) :=
  rel_cyl _ _ ((l i).rel_cut V)

@[xfer] theorem relCut.crossManyQuotIso :
    ((Link.tensor l).quot (relCut.crossMany h)).relIso
      (Link.tensor fun i => (l i).quot (h i))
      (Cut.crossManyQuotIso U) (Cut.crossManyQuotIso u) :=
  show relHom _ _ _ _ from
    (relHom.tensor fun i => (l i).rel_proj (h i)).descend (relCut.crossMany h) le_rfl

variable [F.LExact]

@[xfer] theorem relCut.tensorSub :
    (Link.tensor fun i => (l i).sub (h i)).relHom
      ((Link.tensor l).sub (relCut.tensor h))
      (Cut.tensorSub U) (Cut.tensorSub u) :=
  (relHom.tensor fun i => (l i).rel_incl (h i)).toRange

@[xfer] theorem relCut.tensorSubIsoOf (hi : Injective (Hom.tensor fun i => (U i).incl)) :
    (Link.tensor fun i => (l i).sub (h i)).relIso
      ((Link.tensor l).sub (relCut.tensor h))
      (Cut.tensorSubIsoOf U hi)
      (Cut.tensorSubIsoOf u ((relHom.tensor fun i => (l i).rel_incl (h i)).injective hi)) :=
  relCut.tensorSub h

@[xfer] theorem relCut.tensorSubIso [C.TensorFlat] [D.TensorFlat] :
    (Link.tensor fun i => (l i).sub (h i)).relIso
      ((Link.tensor l).sub (relCut.tensor h))
      (Cut.tensorSubIso U) (Cut.tensorSubIso u) :=
  relCut.tensorSubIsoOf h (Cut.tensor_incl_injective U)

end Link

variable (F) [F.RExact] (U)

omit [F.RExact] in
private theorem root_tensor_iso :
    (Link.tensor fun i => F.root (X i)).iso.hom = (F.tensorIso X).hom := by
  rw [Link.tensor_iso_hom]
  change Hom.tensor (fun i => (F.obj (X i)).id) ∘ₒ _ = _
  simp

theorem map_tensorIso_tensor :
    (F.tensorIso X).hom.map (F.cut (Cut.tensor U)) = Cut.tensor fun i => F.cut (U i) := by
  simpa [Link.relCut, Link.cut, root_tensor_iso] using
    (Link.relCut.tensor fun i => F.root_rel_cut (U i))

theorem map_tensorIso_crossMany :
    (F.tensorIso X).hom.map (F.cut (Cut.crossMany U)) = Cut.crossMany fun i => F.cut (U i) := by
  simpa [Link.relCut, Link.cut, root_tensor_iso] using
    (Link.relCut.crossMany fun i => F.root_rel_cut (U i))

theorem map_tensorIso_cyl (i : ι) (V : (X i).Cut) :
    (F.tensorIso X).hom.map (F.cut (cyl X i V)) = cyl _ i (F.cut V) := by
  simpa [Link.relCut, Link.cut, root_tensor_iso] using
    (Link.rel_cyl (fun i => F.root (X i)) i (F.root_rel_cut V))

theorem cut_tensor :
    F.cut (Cut.tensor U) =
      (F.tensorIso X).symm.hom.map (Cut.tensor fun i => F.cut (U i)) := by
  rw [← map_tensorIso_tensor, Iso.symm_hom_map]

theorem cut_crossMany :
    F.cut (Cut.crossMany U) =
      (F.tensorIso X).symm.hom.map (Cut.crossMany fun i => F.cut (U i)) := by
  rw [← map_tensorIso_crossMany, Iso.symm_hom_map]

theorem cut_cyl (i : ι) (V : (X i).Cut) :
    F.cut (cyl X i V) = (F.tensorIso X).symm.hom.map (cyl _ i (F.cut V)) := by
  rw [← map_tensorIso_cyl, Iso.symm_hom_map]

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
