module

public import OAI.NumberTheory.BSD.Cat.Neutral.Basic
public import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
public import OAI.NumberTheory.BSD.Cat.FiberTensor
public import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Cat.NaryCompose

/-!
# Tensor structure on the neutral category

Given binary closure (`A.Ntensor`). The functors `A.nG`, `A.nC` are
monoidal and preserve tensors (including n-ary) on objects definitionally,
with comparison isos identity.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

open Bundle

variable (A : AC) [A.Tensor] [A.Ntensor]

@[implicit_reducible] def nBinary : A.nKit.Binary where
  munit := A.unit.nmark A.neutral_unit
  mtens x y := Bundle.nmark _ ((NMark.h x).tens (NMark.h y))
  wtens := Integral.tens
  wassoc x y z := (Bundle.assoc (NMark.bundle x) (NMark.bundle y) (NMark.bundle z)).hom.integral
  wbraid x y := (Bundle.braid (NMark.bundle x) (NMark.bundle y)).hom.integral
  wunitLeft x := (Bundle.unitLeft (NMark.bundle x)).hom.integral
  wunitRight x := (Bundle.unitRight (NMark.bundle x)).hom.integral

private theorem packFold_step {C : Stage} [C.Tensor] {n : ℕ} (X : Fin (n+1) → C.Obj) :
    (packFoldIso X).hom =
      (packSucc X).symm.hom ∘ₒ ((X 0).id ⊗ₕ (packFoldIso fun i => X i.succ).hom) := by
  ext x
  apply (packSucc X).injective
  refine Eq.trans ?_ ((packSucc X).apply_symm_apply
    (((X 0).id ⊗ₕ (packFoldIso fun i => X i.succ).hom) x)).symm
  exact congrArg ((X 0).id ⊗ₕ (packFoldIso fun i => X i.succ).hom)
    ((packFoldIso X).symm_apply_apply x)

omit [A.Ntensor] in
private theorem pack_zero (B : Fin 0 → A.Bundle) :
    A.unit.Integral (Bundle.pack B) (Obj.packZero (fun i => (B i).fiber)).symm.hom :=
  ⟨_, (AddFun.Link.rel_packZero fun i => (B i).link).symm⟩

omit [A.Ntensor] in
private theorem pack_succ {n : ℕ} (B : Fin (n+1) → A.Bundle) :
    (B 0 ⊗ᵦ Bundle.pack (fun i => B i.succ)).Integral (Bundle.pack B)
      (Obj.packSucc (fun i => (B i).fiber)).symm.hom :=
  ⟨_, (AddFun.Link.rel_packSucc fun i => (B i).link).symm⟩

theorem integral_packFold {n : ℕ} {X : Fin n → A.G.Obj} (x : ∀ i, A.NMark (X i)) :
    (NMark.bundle (A.nBinary.mfold x)).Integral (Bundle.pack fun i => (x i).bundle)
      (packFoldIso X).hom := by
  induction n with
  | zero =>
    have h := pack_zero A (fun i => (x i).bundle)
    erw [Obj.packZero, Obj.Iso.symm_symm] at h
    exact h
  | succ n ih =>
    rw [packFold_step X]
    exact (pack_succ A fun i => (x i).bundle).comp
      ((Integral.id (x 0).bundle).tens (ih (fun i => x i.succ)))

instance : A.nKit.Tensor where
  toBinary := A.nBinary
  mpack x := Bundle.nmark _ (Neutral.pack fun i => NMark.h (x i))
  wpack x := integral_packFold A x

instance : A.N.Tensor := inferInstanceAs A.nKit.stage.Tensor
instance : A.N.TensorVol := inferInstanceAs A.nKit.stage.TensorVol
instance : A.N.TensorFlat := inferInstanceAs A.nKit.stage.TensorFlat
instance : A.nG.Monoidal := inferInstanceAs A.nKit.forget.Monoidal

theorem nb_unit : A.nb A.N.unit = A.unit := rfl

theorem nb_tens (X Y : A.N.Obj) : A.nb (X ⊗ₒ Y) = A.nb X ⊗ᵦ A.nb Y := rfl

theorem nb_pack {n : ℕ} (X : Fin n → A.N.Obj) :
    A.nb (Obj.pack X) = Bundle.pack (fun i => A.nb (X i)) := rfl

theorem nb_tensor {ι : Type*} [Finite ι] (X : ι → A.N.Obj) :
    A.nb (Obj.tensor X) = Bundle.tensor (fun i => A.nb (X i)) := rfl

theorem nG_tensIso (X Y : A.N.Obj) : A.nG.tensIso X Y = .refl _ := rfl

theorem nG_unitIso : A.nG.unitIso = .refl _ := rfl

theorem nG_packIso {n : ℕ} (X : Fin n → A.N.Obj) :
    A.nG.packIso X = .refl _ := A.nKit.forget_packIso X

theorem nG_tensorIso {ι : Type*} [Finite ι] (X : ι → A.N.Obj) :
    A.nG.tensorIso X = .refl _ := A.nKit.forget_tensorIso X

variable {X X' Y Y' : A.N.Obj}

theorem nbMap_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    A.nbMap (f ⊗ₕ g) = A.nbMap f ⊗ₕᵦ A.nbMap g := Bundle.Hom.ext_fiber rfl

theorem nbIso_assoc (X Y Z : A.N.Obj) :
    A.nbIso (X.assoc Y Z) = Bundle.assoc (A.nb X) (A.nb Y) (A.nb Z) :=
  Bundle.Iso.ext_fiber rfl

theorem nbIso_braid (X Y : A.N.Obj) :
    A.nbIso (X.braid Y) = Bundle.braid (A.nb X) (A.nb Y) :=
  Bundle.Iso.ext_fiber rfl

theorem nbIso_unitLeft (X : A.N.Obj) :
    A.nbIso X.unitLeft = Bundle.unitLeft (A.nb X) := Bundle.Iso.ext_fiber rfl

theorem nbIso_unitRight (X : A.N.Obj) :
    A.nbIso X.unitRight = Bundle.unitRight (A.nb X) := Bundle.Iso.ext_fiber rfl

theorem nG_map_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    A.nG.map (f ⊗ₕ g) = A.nG.map f ⊗ₕ A.nG.map g := rfl

theorem nC_map_tens (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    A.nC.map (f ⊗ₕ g) = A.nC.map f ⊗ₕ A.nC.map g :=
  congrArg Bundle.Hom.obj (A.nbMap_tens f g)

instance : A.nC.Monoidal where
  tens _ _ := .refl _
  unit := .refl _
  naturality f g := A.nC_map_tens f g
  assoc X Y Z := by
    change ((A.nC.obj X).id ⊗ₕ (A.nC.obj Y ⊗ₒ A.nC.obj Z).id) ∘ₒ _ =
      _ ∘ₒ ((A.nC.obj X ⊗ₒ A.nC.obj Y).id ⊗ₕ (A.nC.obj Z).id) ∘ₒ _
    rw [Obj.id_tens_id, Obj.id_tens_id]
    exact congrArg (fun e => (Bundle.Iso.obj e).hom) (A.nbIso_assoc X Y Z)
  braid X Y :=
    congrArg (fun e => (Bundle.Iso.obj e).hom) (A.nbIso_braid X Y)
  unitLeft X := by
    change _ = _ ∘ₒ (A.C.unit.id ⊗ₕ (A.nC.obj X).id) ∘ₒ _
    rw [Obj.id_tens_id]
    exact congrArg (fun e => (Bundle.Iso.obj e).hom) (A.nbIso_unitLeft X)
  unitRight X := by
    change _ = _ ∘ₒ ((A.nC.obj X).id ⊗ₕ A.C.unit.id) ∘ₒ _
    rw [Obj.id_tens_id]
    exact congrArg (fun e => (Bundle.Iso.obj e).hom) (A.nbIso_unitRight X)

theorem nC_tensIso (X Y : A.N.Obj) : A.nC.tensIso X Y = .refl _ := rfl

theorem nC_unitIso : A.nC.unitIso = .refl _ := rfl

theorem nIso_monoidal : A.nIso.IsMonoidal where
  tens X Y := by
    constructor
    rw [AddFun.comp_tensIso_hom]
    have h : A.η.map (A.nC.tensIso X Y).hom = _ := A.η.map_id (A.nC.obj (X ⊗ₒ Y))
    rw [h]
    rfl
  unit := by
    constructor
    rw [AddFun.comp_unitIso_hom]
    have h : A.η.map A.nC.unitIso.hom = _ := A.η.map_id A.C.unit
    rw [h]
    rfl

theorem nC_packIso {n : ℕ} (X : Fin n → A.N.Obj) :
    A.nC.packIso X = .refl _ := by
  have h := (AddFun.TCompatible.pack A.nIso_monoidal A.nIso.sq X).w
  rw [AddFun.comp_packIso_hom, A.nG_packIso, ← Obj.Hom.assoc] at h
  apply Obj.Iso.ext_hom
  apply A.η_injective (A.nb (Obj.pack X)).free
  rw [Obj.Iso.refl_hom, A.η.map_id]
  exact (Obj.Hom.cancel_left (A.nIso.app (Obj.pack X)).injective).mp h

theorem nC_tensorIso {ι : Type*} [Finite ι] (X : ι → A.N.Obj) :
    A.nC.tensorIso X = .refl _ := A.nC_packIso _

theorem nG_root_tens (X Y : A.N.Obj) :
    (A.nG.root X).tens (A.nG.root Y) = A.nG.root (X ⊗ₒ Y) :=
  AddFun.Link.ext (Obj.Iso.ext_hom (id_tens_id (A.nG.obj X) (A.nG.obj Y)))

theorem nG_root_pack {n : ℕ} (X : Fin n → A.N.Obj) :
    AddFun.Link.pack (fun i => A.nG.root (X i)) = A.nG.root (Obj.pack X) := by
  apply AddFun.Link.ext
  apply Obj.Iso.ext_hom
  rw [AddFun.Link.pack_iso_hom, A.nG_packIso]
  exact pack_id (fun i => A.nG.obj (X i))

theorem nG_root_tensor {ι : Type*} [Finite ι] (X : ι → A.N.Obj) :
    AddFun.Link.tensor (fun i => A.nG.root (X i)) = A.nG.root (Obj.tensor X) :=
  A.nG_root_pack _

theorem nG_map_pack {n : ℕ} {X Y : Fin n → A.N.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    A.nG.map (Obj.Hom.pack f) = Obj.Hom.pack (fun i => A.nG.map (f i)) := by
  have h := A.nG.packIso_nat f
  rw [A.nG_packIso, A.nG_packIso] at h
  exact h

theorem nG_map_tensor {ι : Type*} [Finite ι] {X Y : ι → A.N.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    A.nG.map (Obj.Hom.tensor f) = Obj.Hom.tensor (fun i => A.nG.map (f i)) :=
  A.nG_map_pack _

theorem nC_root_tens (X Y : A.N.Obj) :
    (A.nC.root X).tens (A.nC.root Y) = A.nC.root (X ⊗ₒ Y) :=
  AddFun.Link.ext (Obj.Iso.ext_hom (id_tens_id (A.nC.obj X) (A.nC.obj Y)))

theorem nC_root_pack {n : ℕ} (X : Fin n → A.N.Obj) :
    AddFun.Link.pack (fun i => A.nC.root (X i)) = A.nC.root (Obj.pack X) := by
  apply AddFun.Link.ext
  apply Obj.Iso.ext_hom
  rw [AddFun.Link.pack_iso_hom, A.nC_packIso]
  exact pack_id (fun i => A.nC.obj (X i))

theorem nC_root_tensor {ι : Type*} [Finite ι] (X : ι → A.N.Obj) :
    AddFun.Link.tensor (fun i => A.nC.root (X i)) = A.nC.root (Obj.tensor X) :=
  A.nC_root_pack _

theorem nC_map_pack {n : ℕ} {X Y : Fin n → A.N.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    A.nC.map (Obj.Hom.pack f) = Obj.Hom.pack (fun i => A.nC.map (f i)) := by
  have h := A.nC.packIso_nat f
  rw [A.nC_packIso, A.nC_packIso] at h
  exact h

theorem nC_map_tensor {ι : Type*} [Finite ι] {X Y : ι → A.N.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    A.nC.map (Obj.Hom.tensor f) = Obj.Hom.tensor (fun i => A.nC.map (f i)) :=
  A.nC_map_pack _

end OAI.NumberTheory.BSD.AC
