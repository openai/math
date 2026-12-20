module
public import OAI.NumberTheory.BSD.C10.Mold.Direct
public import OAI.NumberTheory.BSD.Cat.Direct.Tensor
public import OAI.NumberTheory.BSD.Cat.Nary
public import OAI.NumberTheory.BSD.C10.Scan.Tens
public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.Cat.TensPi
import OAI.NumberTheory.BSD.Cat.TensPiCut
import OAI.NumberTheory.BSD.Cat.Grid.NCutFlat
import OAI.NumberTheory.BSD.Cat.Neutral.Nary

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage.Direct
variable {C : Stage} [C.Tensor]
  {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]

theorem cut_tensRight {X Z : C.Obj} {Y : ι → C.Obj} (d : Direct X Y)
    (U : ∀ i, (Y i).Cut) (V : Z.Cut) :
    (d.tensRight Z).cut (fun i => U i ⊗ₛ V) = d.cut U ⊗ₛ V := by
  apply le_antisymm
  · refine (cut_le _).mpr fun i => ?_
    rw [inj_tensRight, Hom.map_tens, Hom.id_map]
    exact Cut.tens_mono (d.map_inj_le U i) le_rfl
  · refine (le_cut _).mpr fun i => ?_
    rw [proj_tensRight, Hom.map_tens, Hom.id_map, map_proj_cut]

theorem cut_tensor {X : ι → C.Obj} {Y : ∀ i, κ i → C.Obj}
    (d : ∀ i, Direct (X i) (Y i)) (U : ∀ i j, (Y i j).Cut) :
    (tensor d).cut (fun a => Cut.tensor (fun i => U i (a i))) =
      Cut.tensor (fun i => (d i).cut (U i)) := by
  apply le_antisymm
  · refine (cut_le _).mpr fun a => ?_
    rw [inj_tensor]
    exact Hom.map_tensor_le_tensor fun i => (d i).map_inj_le (U i) (a i)
  · refine (le_cut _).mpr fun a => ?_
    rw [proj_tensor]
    exact Hom.map_tensor_le_tensor fun i => ((d i).map_proj_cut (U i) (a i)).le

end OAI.NumberTheory.ShaFiniteness.Stage.Direct

namespace OAI.NumberTheory.BSD

namespace AC
variable (A : AC) [A.Tensor] [A.Ntensor]
  {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]

theorem nG_direct_tensor {X : ι → A.N.Obj} {Y : ∀ i, κ i → A.N.Obj}
    (d : ∀ i, Direct (X i) (Y i)) :
    (Direct.tensor d).map A.nG = Direct.tensor (fun i => (d i).map A.nG) :=
  Direct.ext (fun a => A.nG_map_tensor (fun i => (d i).proj (a i)))

private theorem nG_tensorSplit (i : ι) (X : ι → A.N.Obj) :
    A.nG.mapIso (tensorSplit i X) = tensorSplit i (fun j => A.nG.obj (X j)) := by
  have h := AddFun.Link.rel_tensorSplit i (fun j => A.nG.root (X j))
  rw [A.nG_root_tensor, A.nG_root_tensor, A.nG_root_tens] at h
  exact Iso.ext_hom h.hom.comm

end AC

namespace C10.Mold

variable {G : PhaseGroup} {D : Deck G}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem factor (m l : ι → ℝ) (i : ι) :
    m i * (∏ j : {j // j ≠ i}, l j) = ∏ j, if j = i then m j else l j := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl (fun j _ => (ite_eq_right j.property).symm))

private theorem split_sum (m l : ι → ℝ) (i : ι) :
    ∑ j, m j * (∏ k : {k // k ≠ j}, l k) =
      m i * (∏ j : {j // j ≠ i}, l j) +
        l i * (∑ j : {j // j ≠ i}, m j * ∏ k : {k // k ≠ j}, l k.val.val) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [factor, Fintype.prod_eq_mul_prod_subtype_ne _ i, ite_eq_right (Ne.symm j.property),
    factor (fun k => m k.val) (fun k => l k.val) j]
  simp only [Subtype.val_inj]

end

section Coherence

variable {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
  {X : ι → D.A.N.Obj} (M : ∀ i, Mold D (X i))

theorem len_tensor : len (tensor M).cut = ∏ i, len (M i).cut :=
  Cut.len_tensor _

@[simp] theorem tensor_blank (D : Deck G) (X : ι → D.A.N.Obj) :
    tensor (fun i => blank D (X i)) = blank D (Obj.tensor X) :=
  Mold.ext (Cut.tensor_top _) (Finset.sum_const_zero)

theorem tensor_of_isEmpty [IsEmpty ι] : tensor M = blank D (Obj.tensor X) := by
  rw [show M = fun i => blank D (X i) from funext fun i => isEmptyElim i, tensor_blank]

theorem via_tensor {Y : ι → D.A.N.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    (tensor M).via (Hom.tensor f) = tensor (fun i => (M i).via (f i)) := by
  refine Mold.ext ?_ rfl
  rw [via_cut, D.A.nG_map_tensor]
  exact Hom.map_tensor _ (fun i => (M i).cut)

private theorem viaIso_cut {X Y : D.A.N.Obj} (M : Mold D X) (e : X ≅ₒ Y) :
    (M.via e.hom).cut = (D.A.nG.mapIso e).hom.map M.cut := rfl

theorem via_tensorEquiv (e : κ ≃ ι) :
    (tensor (fun j => M (e j))).via (tensorEquiv e X).hom = tensor M := by
  refine Mold.ext ?_ (e.sum_comp (fun i => (M i).shift))
  rw [viaIso_cut, D.A.nG_tensorEquiv]
  exact map_tensorEquiv_tensor e (fun i => (M i).cut)

theorem via_tensorSum {X : ι ⊕ κ → D.A.N.Obj} (M : ∀ i, Mold D (X i)) :
    (tensor M).via (tensorSum X).hom =
      (tensor (fun i => M (.inl i))).tens (tensor (fun j => M (.inr j))) := by
  refine Mold.ext ?_ (Fintype.sum_sum_type (fun i => (M i).shift))
  rw [viaIso_cut, D.A.nG_tensorSum, tens_cut, tensor_cut, tensor_cut, tensor_cut]
  exact map_tensorSum_tensor (fun i => (M i).cut)

theorem via_tensorSplit [DecidableEq ι] (i : ι) :
    (tensor M).via (tensorSplit i X).hom =
      (M i).tens (tensor (fun j : {j // j ≠ i} => M j)) := by
  refine Mold.ext ?_ (Fintype.sum_eq_add_sum_subtype_ne (fun i => (M i).shift) i)
  rw [viaIso_cut, D.A.nG_tensorSplit]
  exact map_tensorSplit_tensor i (fun i => (M i).cut)

end Coherence

variable {ι : Type} [fi : Fintype ι] {X : ι → D.A.N.Obj}
  (M : ∀ i, Mold D (X i)) (h : ∀ i, (M i).Good)

theorem via_symm_hom {X Y : D.A.N.Obj} (M : Mold D X) (e : X ≅ₒ Y) :
    (M.via e.hom).via e.symm.hom = M := by
  rw [← via_comp, Iso.symm_hom_comp, via_id]

theorem via_injective {X Y : D.A.N.Obj} (e : X ≅ₒ Y) :
    Function.Injective (fun M : Mold D X => M.via e.hom) :=
  (show Function.LeftInverse (fun M => M.via e.symm.hom) (fun M : Mold D X => M.via e.hom)
    from fun M => via_symm_hom M e).injective

section

include h

theorem good_tensor : (tensor M).Good := by
  classical
  induction ι, (inferInstance : Finite ι) using finite_split_induction generalizing fi with
  | empty =>
    rw [tensor_of_isEmpty]
    exact good_blank ..
  | split ι i ih =>
    rw [← via_symm_hom (tensor M) (tensorSplit i X), via_tensorSplit]
    exact ((h i).tens (ih _ (fun _ => h _))).via _

theorem tr_tensor (z) : (tensor M).tr z = tensor (fun i => (M i).tr z) := by
  classical
  induction ι, (inferInstance : Finite ι) using finite_split_induction generalizing fi with
  | empty => rw [tensor_of_isEmpty, tensor_of_isEmpty, tr_blank]
  | split ι i ih =>
    apply via_injective (tensorSplit i X)
    beta_reduce
    rw [← (good_tensor M h).tr_via, via_tensorSplit, via_tensorSplit,
      (h i).tr_tens (good_tensor _ fun j => h _), ih _ (fun _ => h _)]

theorem mom_tensor_le [Laws] [de : DecidableEq ι] :
    (tensor M).mom ≤ ∑ i, (M i).mom * ∏ j : {j // j ≠ i}, len (M j).cut := by
  induction ι, (inferInstance : Finite ι) using finite_split_induction generalizing fi de with
  | empty => simp [tensor_of_isEmpty, mom_blank]
  | split ι i ih =>
    let M' := fun j : {j // j ≠ i} => M j
    have h' (j) : (M' j).Good := h _
    rw [← mom_via _ (tensorSplit i X).injective, via_tensorSplit,
      split_sum (fun i => (M i).mom) (fun i => len (M i).cut) i]
    apply (mom_tens_le _ _ (h i).good (good_tensor _ h').good).trans
    rw [len_tensor]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih M' h') (len_nonneg _))

end

section Sums

variable {κ : Type} [Finite κ] {Z : D.A.N.Obj} {Y : κ → D.A.N.Obj}
  {P : Mold D Z} {s : Direct Z Y} {m : ∀ j, Mold D (Y j)}

theorem IsSum.tensRight (hs : P.IsSum s m) {Z'} (Q : Mold D Z') :
    (P.tens Q).IsSum (s.tensRight Z') (fun j => (m j).tens Q) where
  cut := by
    rw [tens_cut, hs.cut]
    exact (Direct.cut_tensRight _ _ _).symm
  shift i := congrArg (· + Q.shift) (hs.shift i)

theorem IsSum.cyl (hs : P.IsSum s m) (Z') :
    (P.cyl Z').IsSum (s.tensRight Z') (fun j => (m j).cyl Z') :=
  hs.tensRight _

variable {M}

theorem IsSum.tensor {K : ι → Type} [∀ i, Finite (K i)] {Y : ∀ i, K i → D.A.N.Obj}
    {s : ∀ i, Direct (X i) (Y i)} {m : ∀ i j, Mold D (Y i j)}
    (hs : ∀ i, (M i).IsSum (s i) (m i)) :
    (tensor M).IsSum (Direct.tensor s) (fun a => tensor fun i => m i (a i)) where
  cut := by
    rw [tensor_cut, D.A.nG_direct_tensor,
      funext (fun i => (hs i).cut)]
    exact (Direct.cut_tensor _ _).symm
  shift a := Finset.sum_congr rfl (fun i _ => (hs i).shift (a i))

end Sums

section Binary

variable {X Y Z T : D.A.N.Obj} (M : Mold D X) (N : Mold D Y) (P : Mold D Z)

theorem via_tensPi (κ : Type) [Finite κ] :
    (M.tens (N.copies κ)).via (tensPi X (fun _ => Y)).hom = (M.tens N).copies κ :=
  Mold.ext (map_tensPi_tens M.cut (fun _ => N.cut)) rfl

theorem via_assoc_symm :
    (M.tens (N.tens P)).via (X.assoc Y Z).symm.hom = (M.tens N).tens P := by
  rw [← via_assoc, via_symm_hom]

theorem via_interchange (Q : Mold D T) :
    ((M.tens N).tens (P.tens Q)).via (X.interchange Y Z T).hom =
      (M.tens P).tens (N.tens Q) := by
  simp only [interchange, Iso.trans_hom, Iso.tens_hom, Iso.refl_hom,
    via_comp, via_assoc, via_tens, via_id, via_assoc_symm, via_braid]

end Binary

end C10.Mold
end OAI.NumberTheory.BSD
