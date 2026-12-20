module
public import OAI.NumberTheory.BSD.Cat.External.Cut
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Tensor operations on Externals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y Z : P.External}

variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]

section
variable (P)

@[implicit_reducible] def _root_.OAI.NumberTheory.ShaFiniteness.Stage.Transport.unit : P.External :=
  ⟨fun i => (C i).unit, D.unit, P.unitLink⟩

@[simp, extproj] theorem unit_fin (i : ι) :
    P.unit.fin i = (C i).unit := rfl
@[simp, extproj] theorem unit_lim :
    P.unit.lim = D.unit := rfl

end

@[implicit_reducible] def tens (X Y : P.External) : P.External :=
  ⟨fun i => (X.fin i) ⊗ₒ (Y.fin i), X.lim ⊗ₒ Y.lim, X.link.tens Y.link⟩

@[simp, extproj] theorem tens_fin (X Y : P.External) (i : ι) :
    (tens X Y).fin i = (X.fin i) ⊗ₒ (Y.fin i) := rfl
@[simp, extproj] theorem tens_lim (X Y : P.External) :
    (tens X Y).lim = X.lim ⊗ₒ Y.lim := rfl

scoped infixr:72 " ⊗ₓ " => tens

variable {X' Y' : P.External}

@[implicit_reducible] def Hom.tens (f : X ⟶ₓ X') (g : Y ⟶ₓ Y') : X ⊗ₓ Y ⟶ₓ X' ⊗ₓ Y' :=
  ⟨fun i => (f.fin i) ⊗ₕ (g.fin i), f.lim ⊗ₕ g.lim, f.link.tens g.link⟩

@[simp, extproj] theorem Hom.tens_fin (f : X ⟶ₓ X') (g : Y ⟶ₓ Y') (i : ι) :
    (Hom.tens f g).fin i = (f.fin i) ⊗ₕ (g.fin i) := rfl
@[simp, extproj] theorem Hom.tens_lim (f : X ⟶ₓ X') (g : Y ⟶ₓ Y') :
    (Hom.tens f g).lim = f.lim ⊗ₕ g.lim := rfl

scoped infixr:72 " ⊗ₕₓ " => Hom.tens

@[implicit_reducible] def Iso.tens (e : X ≅ₓ X') (f : Y ≅ₓ Y') : X ⊗ₓ Y ≅ₓ X' ⊗ₓ Y' :=
  ⟨fun i => (e.fin i).tens (f.fin i), e.lim.tens f.lim, (e.hom ⊗ₕₓ f.hom).link⟩

@[simp, extproj] theorem Iso.tens_fin (e : X ≅ₓ X') (f : Y ≅ₓ Y') (i : ι) :
    (Iso.tens e f).fin i = (e.fin i).tens (f.fin i) := rfl
@[simp, extproj] theorem Iso.tens_lim (e : X ≅ₓ X') (f : Y ≅ₓ Y') :
    (Iso.tens e f).lim = e.lim.tens f.lim := rfl

@[implicit_reducible] def assoc (X Y Z : P.External) : (X ⊗ₓ Y) ⊗ₓ Z ≅ₓ X ⊗ₓ Y ⊗ₓ Z :=
  ⟨fun i => (X.fin i).assoc (Y.fin i) (Z.fin i), X.lim.assoc Y.lim Z.lim, X.link.rel_assoc Y.link Z.link⟩

@[simp, extproj] theorem assoc_fin (X Y Z : P.External) (i : ι) :
    (assoc X Y Z).fin i = (X.fin i).assoc (Y.fin i) (Z.fin i) := rfl
@[simp, extproj] theorem assoc_lim (X Y Z : P.External) :
    (assoc X Y Z).lim = X.lim.assoc Y.lim Z.lim := rfl

@[implicit_reducible] def braid (X Y : P.External) : X ⊗ₓ Y ≅ₓ Y ⊗ₓ X :=
  ⟨fun i => (X.fin i).braid (Y.fin i), X.lim.braid Y.lim, X.link.rel_braid Y.link⟩

@[simp, extproj] theorem braid_fin (X Y : P.External) (i : ι) :
    (braid X Y).fin i = (X.fin i).braid (Y.fin i) := rfl
@[simp, extproj] theorem braid_lim (X Y : P.External) :
    (braid X Y).lim = X.lim.braid Y.lim := rfl

@[implicit_reducible] def unitLeft (X : P.External) : P.unit ⊗ₓ X ≅ₓ X :=
  ⟨fun i => (X.fin i).unitLeft, X.lim.unitLeft, X.link.rel_unitLeft⟩

@[simp, extproj] theorem unitLeft_fin (X : P.External) (i : ι) :
    (unitLeft X).fin i = (X.fin i).unitLeft := rfl
@[simp, extproj] theorem unitLeft_lim (X : P.External) :
    (unitLeft X).lim = X.lim.unitLeft := rfl

@[implicit_reducible] def unitRight (X : P.External) : X ⊗ₓ P.unit ≅ₓ X :=
  ⟨fun i => (X.fin i).unitRight, X.lim.unitRight, X.link.rel_unitRight⟩

@[simp, extproj] theorem unitRight_fin (X : P.External) (i : ι) :
    (unitRight X).fin i = (X.fin i).unitRight := rfl
@[simp, extproj] theorem unitRight_lim (X : P.External) :
    (unitRight X).lim = X.lim.unitRight := rfl

theorem Iso.tens_hom (e : X ≅ₓ X') (f : Y ≅ₓ Y') : (e.tens f).hom = e.hom ⊗ₕₓ f.hom := rfl

@[simp] theorem id_tens_id (X Y : P.External) :
    X.id ⊗ₕₓ Y.id = (X ⊗ₓ Y).id := by
  ext i : 1
  dsimp only [extproj]
  exact Obj.id_tens_id _ _

theorem Hom.tens_comp {X'' Y'' : P.External} (f' : X' ⟶ₓ X'') (f : X ⟶ₓ X')
    (g' : Y' ⟶ₓ Y'') (g : Y ⟶ₓ Y') :
    (f' ∘ₓ f) ⊗ₕₓ (g' ∘ₓ g) = f' ⊗ₕₓ g' ∘ₓ f ⊗ₕₓ g := by
  ext i : 1
  dsimp only [extproj]
  exact Obj.Hom.tens_comp _ _ _ _

variable {κ : Type*} [Finite κ] {A B : κ → P.External}

@[implicit_reducible] def tensor (A : κ → P.External) : P.External :=
  ⟨fun i => Obj.tensor (fun j => (A j).fin i),
   Obj.tensor (fun j => (A j).lim),
   Link.tensor fun j => (A j).link⟩

@[simp, extproj] theorem tensor_fin (A : κ → P.External) (i : ι) :
    (tensor A).fin i = Obj.tensor (fun j => (A j).fin i) := rfl
@[simp, extproj] theorem tensor_lim (A : κ → P.External) :
    (tensor A).lim = Obj.tensor (fun j => (A j).lim) := rfl

@[implicit_reducible] def Hom.tensor (f : ∀ j, A j ⟶ₓ B j) : tensor A ⟶ₓ tensor B :=
  ⟨fun i => Obj.Hom.tensor (fun j => (f j).fin i),
   Obj.Hom.tensor (fun j => (f j).lim),
   without_expected_type Link.rel_tensor fun j => (f j).link⟩

@[simp, extproj] theorem Hom.tensor_fin (f : ∀ j, A j ⟶ₓ B j) (i : ι) :
    (Hom.tensor f).fin i = Obj.Hom.tensor (fun j => (f j).fin i) := rfl
@[simp, extproj] theorem Hom.tensor_lim (f : ∀ j, A j ⟶ₓ B j) :
    (Hom.tensor f).lim = Obj.Hom.tensor (fun j => (f j).lim) := rfl

@[implicit_reducible] def Iso.tensor (e : ∀ j, A j ≅ₓ B j) : tensor A ≅ₓ tensor B :=
  ⟨fun i => Obj.Iso.tensor (fun j => (e j).fin i),
   Obj.Iso.tensor (fun j => (e j).lim),
   without_expected_type Link.rel_tensor_iso fun j => (e j).link⟩

@[simp, extproj] theorem Iso.tensor_fin (e : ∀ j, A j ≅ₓ B j) (i : ι) :
    (Iso.tensor e).fin i = Obj.Iso.tensor (fun j => (e j).fin i) := rfl
@[simp, extproj] theorem Iso.tensor_lim (e : ∀ j, A j ≅ₓ B j) :
    (Iso.tensor e).lim = Obj.Iso.tensor (fun j => (e j).lim) := rfl

section
variable [P.Exact]

@[implicit_reducible] def Cut.tens (U : X.Cut) (V : Y.Cut) : (X ⊗ₓ Y).Cut :=
  ⟨fun i => (U.fin i) ⊗ₛ (V.fin i), U.lim ⊗ₛ V.lim, (U.incl ⊗ₕₓ V.incl).range.link⟩

@[simp, extproj] theorem Cut.tens_fin (U : X.Cut) (V : Y.Cut) (i : ι) :
    (Cut.tens U V).fin i = (U.fin i) ⊗ₛ (V.fin i) := rfl
@[simp, extproj] theorem Cut.tens_lim (U : X.Cut) (V : Y.Cut) :
    (Cut.tens U V).lim = U.lim ⊗ₛ V.lim := rfl

scoped infixr:72 " ⊗ₛₓ " => Cut.tens

@[implicit_reducible] def Cut.cross (U : X.Cut) (V : Y.Cut) : (X ⊗ₓ Y).Cut :=
  ⟨fun i => (U.fin i).cross (V.fin i), U.lim.cross V.lim, (U ⊗ₛₓ (⊤ : Y.Cut) ⊔ (⊤ : X.Cut) ⊗ₛₓ V).link⟩

@[simp, extproj] theorem Cut.cross_fin (U : X.Cut) (V : Y.Cut) (i : ι) :
    (Cut.cross U V).fin i = (U.fin i).cross (V.fin i) := rfl
@[simp, extproj] theorem Cut.cross_lim (U : X.Cut) (V : Y.Cut) :
    (Cut.cross U V).lim = U.lim.cross V.lim := rfl

@[implicit_reducible] def Cut.tensor (U : ∀ j, (A j).Cut) : (tensor A).Cut :=
  ⟨fun i => Obj.Cut.tensor (fun j => (U j).fin i),
   Obj.Cut.tensor (fun j => (U j).lim),
   (Hom.tensor fun j => (U j).incl).range.link⟩

@[simp, extproj] theorem Cut.tensor_fin (U : ∀ j, (A j).Cut) (i : ι) :
    (Cut.tensor U).fin i = Obj.Cut.tensor (fun j => (U j).fin i) := rfl
@[simp, extproj] theorem Cut.tensor_lim (U : ∀ j, (A j).Cut) :
    (Cut.tensor U).lim = Obj.Cut.tensor (fun j => (U j).lim) := rfl

@[implicit_reducible] def Cut.crossMany (U : ∀ j, (A j).Cut) : (External.tensor A).Cut :=
  ⟨fun i => Obj.Cut.crossMany (fun j => (U j).fin i),
   Obj.Cut.crossMany (fun j => (U j).lim),
   (Hom.tensor fun j => (U j).proj).ker.link⟩

@[simp, extproj] theorem Cut.crossMany_fin (U : ∀ j, (A j).Cut) (i : ι) :
    (Cut.crossMany U).fin i = Obj.Cut.crossMany (fun j => (U j).fin i) := rfl
@[simp, extproj] theorem Cut.crossMany_lim (U : ∀ j, (A j).Cut) :
    (Cut.crossMany U).lim = Obj.Cut.crossMany (fun j => (U j).lim) := rfl

end

variable {υ : Type} [Finite υ]

@[implicit_reducible] def prodTens (X Y Z : P.External) : (X ×ₓ Y) ⊗ₓ Z ≅ₓ X ⊗ₓ Z ×ₓ Y ⊗ₓ Z :=
  ⟨fun i => Obj.prodTens (X.fin i) (Y.fin i) (Z.fin i),
   Obj.prodTens X.lim Y.lim Z.lim,
   ((X.fst Y ⊗ₕₓ Z.id).prod (X.snd Y ⊗ₕₓ Z.id)).link⟩

@[simp, extproj] theorem prodTens_fin (X Y Z : P.External) (i : ι) :
    (prodTens X Y Z).fin i = Obj.prodTens (X.fin i) (Y.fin i) (Z.fin i) := rfl
@[simp, extproj] theorem prodTens_lim (X Y Z : P.External) :
    (prodTens X Y Z).lim = Obj.prodTens X.lim Y.lim Z.lim := rfl

@[implicit_reducible] def tensProd (X Y Z : P.External) : X ⊗ₓ (Y ×ₓ Z) ≅ₓ X ⊗ₓ Y ×ₓ X ⊗ₓ Z :=
  ⟨fun i => Obj.tensProd (X.fin i) (Y.fin i) (Z.fin i),
   Obj.tensProd X.lim Y.lim Z.lim,
   ((X.id ⊗ₕₓ Y.fst Z).prod (X.id ⊗ₕₓ Y.snd Z)).link⟩

@[simp, extproj] theorem tensProd_fin (X Y Z : P.External) (i : ι) :
    (tensProd X Y Z).fin i = Obj.tensProd (X.fin i) (Y.fin i) (Z.fin i) := rfl
@[simp, extproj] theorem tensProd_lim (X Y Z : P.External) :
    (tensProd X Y Z).lim = Obj.tensProd X.lim Y.lim Z.lim := rfl

@[implicit_reducible] def piTens (X : υ → P.External) (Y : P.External) :
    P.pi X ⊗ₓ Y ≅ₓ P.pi (fun j => X j ⊗ₓ Y) :=
  ⟨fun i => Obj.piTens (fun j => (X j).fin i) (Y.fin i),
   Obj.piTens (fun j => (X j).lim) Y.lim,
   (Hom.pi fun j => eval X j ⊗ₕₓ Y.id).link⟩

@[simp, extproj] theorem piTens_fin (X : υ → P.External) (Y : P.External) (i : ι) :
    (piTens X Y).fin i = Obj.piTens (fun j => (X j).fin i) (Y.fin i) := rfl
@[simp, extproj] theorem piTens_lim (X : υ → P.External) (Y : P.External) :
    (piTens X Y).lim = Obj.piTens (fun j => (X j).lim) Y.lim := rfl

@[implicit_reducible] def tensPi (X : P.External) (Y : υ → P.External) :
    X ⊗ₓ P.pi Y ≅ₓ P.pi (fun j => X ⊗ₓ Y j) :=
  ⟨fun i => Obj.tensPi (X.fin i) (fun j => (Y j).fin i),
   Obj.tensPi X.lim (fun j => (Y j).lim),
   (Hom.pi fun j => X.id ⊗ₕₓ eval Y j).link⟩

@[simp, extproj] theorem tensPi_fin (X : P.External) (Y : υ → P.External) (i : ι) :
    (tensPi X Y).fin i = Obj.tensPi (X.fin i) (fun j => (Y j).fin i) := rfl
@[simp, extproj] theorem tensPi_lim (X : P.External) (Y : υ → P.External) :
    (tensPi X Y).lim = Obj.tensPi X.lim (fun j => (Y j).lim) := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
