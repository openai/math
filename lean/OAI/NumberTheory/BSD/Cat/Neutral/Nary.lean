module

public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
public import OAI.NumberTheory.BSD.C03.Nary

/-!
# Compatibility of n-ary tensors on neutrals

Preservation of tensor on maps, boxes and crosses of cuts, and
representative coherence isos (`tensorEquiv`, `tensorSum`).
Closure of clear cuts.
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

variable (A : AC) [A.Tensor] [A.Ntensor]
variable {ι κ : Type*} [Finite ι] [Finite κ]

theorem nG_tensorEquiv (e : ι ≃ κ) (X : κ → A.N.Obj) :
    A.nG.mapIso (tensorEquiv e X) = tensorEquiv e (fun i => A.nG.obj (X i)) := by
  have h := AddFun.Link.rel_tensorEquiv e (fun i => A.nG.root (X i))
  rw [A.nG_root_tensor, A.nG_root_tensor] at h
  exact Iso.ext_hom h.hom.comm

theorem nG_tensorSum (X : ι ⊕ κ → A.N.Obj) :
    A.nG.mapIso (tensorSum X) = tensorSum (fun i => A.nG.obj (X i)) := by
  have h := AddFun.Link.rel_tensorSum (fun i => A.nG.root (X i))
  rw [A.nG_root_tensor, A.nG_root_tensor, A.nG_root_tensor, A.nG_root_tens] at h
  exact Iso.ext_hom h.hom.comm

theorem nbIso_tensorEquiv (e : ι ≃ κ) (X : κ → A.N.Obj) :
    A.nbIso (tensorEquiv e X) = Bundle.tensorEquiv e (fun i => A.nb (X i)) :=
  Bundle.Iso.ext_fiber (A.nG_tensorEquiv e X)

theorem nbIso_tensorSum (X : ι ⊕ κ → A.N.Obj) :
    A.nbIso (tensorSum X) = Bundle.tensorSum (fun i => A.nb (X i)) :=
  Bundle.Iso.ext_fiber (A.nG_tensorSum X)

theorem clearCut_tens {X Y : A.N.Obj} (U : X.Cut) (V : Y.Cut) :
    A.clearCut (U ⊗ₛ V) = A.clearCut U ⊗ₛ A.clearCut V := rfl

theorem clearCut_cross {X Y : A.N.Obj} (U : X.Cut) (V : Y.Cut) :
    A.clearCut (U.cross V) = (A.clearCut U).cross (A.clearCut V) := rfl

section

variable {n : ℕ} {X Y : Fin n → A.N.Obj}

theorem nbMap_pack (f : ∀ i, X i ⟶ₒ Y i) :
    A.nbMap (Hom.pack f) = Bundle.Hom.pack (fun i => A.nbMap (f i)) :=
  Bundle.Hom.ext_fiber (A.nG_map_pack f)

theorem nbIso_pack (e : ∀ i, X i ≅ₒ Y i) :
    A.nbIso (Iso.pack e) = Bundle.Iso.pack (fun i => A.nbIso (e i)) :=
  Bundle.Iso.ext_fiber (Iso.ext_hom (A.nG_map_pack (fun i => (e i).hom)))

theorem clearCut_pack (U : ∀ i, (X i).Cut) :
    A.clearCut (Cut.pack U) = Cut.pack (fun i => A.clearCut (U i)) :=
  congrArg Hom.range (A.nG_map_pack fun i => (U i).incl)

theorem clearCut_packCross (U : ∀ i, (X i).Cut) :
    A.clearCut (Cut.packCross U) = Cut.packCross (fun i => A.clearCut (U i)) :=
  congrArg Hom.ker (A.nG_map_pack fun i => (U i).proj)

end

section

variable {X Y : ι → A.N.Obj}

theorem nbMap_tensor (f : ∀ i, X i ⟶ₒ Y i) :
    A.nbMap (Hom.tensor f) = Bundle.Hom.tensor (fun i => A.nbMap (f i)) :=
  A.nbMap_pack _

theorem nbIso_tensor (e : ∀ i, X i ≅ₒ Y i) :
    A.nbIso (Iso.tensor e) = Bundle.Iso.tensor (fun i => A.nbIso (e i)) :=
  A.nbIso_pack _

theorem clearCut_tensor (U : ∀ i, (X i).Cut) :
    A.clearCut (Cut.tensor U) = Cut.tensor (fun i => A.clearCut (U i)) :=
  A.clearCut_pack _

theorem clearCut_crossMany (U : ∀ i, (X i).Cut) :
    A.clearCut (Cut.crossMany U) = Cut.crossMany (fun i => A.clearCut (U i)) :=
  A.clearCut_packCross _

end

namespace Bundle

variable {A}

section

variable {n : ℕ} {B : Fin n → A.Bundle} {X : ∀ i, (B i).Cut}

theorem Clear.pack (h : ∀ i, (B i).Clear (X i)) :
    (Bundle.pack B).Clear (Obj.Cut.pack X) :=
  (Hom.pack fun i => (B i).incl (X i) (h i).good).clear_range
    (Neutral.pack fun i => (h i).sub) (Neutral.pack fun i => (h i).neutral)

theorem Clear.packCross (h : ∀ i, (B i).Clear (X i)) :
    (Bundle.pack B).Clear (Obj.Cut.packCross X) :=
  (Hom.pack fun i => (B i).proj (X i) (h i).good).clear_ker
    (Neutral.pack fun i => (h i).neutral) (Neutral.pack fun i => (h i).quot)

end

variable {B : ι → A.Bundle} {X : ∀ i, (B i).Cut}

theorem Clear.tensor (h : ∀ i, (B i).Clear (X i)) :
    (Bundle.tensor B).Clear (Obj.Cut.tensor X) :=
  Clear.pack (fun _ => h _)

theorem Clear.crossMany (h : ∀ i, (B i).Clear (X i)) :
    (Bundle.tensor B).Clear (Obj.Cut.crossMany X) :=
  Clear.packCross (fun _ => h _)

end Bundle
end OAI.NumberTheory.BSD.AC
