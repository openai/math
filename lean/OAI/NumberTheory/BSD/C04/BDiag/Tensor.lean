module
public import OAI.NumberTheory.BSD.C04.RDiag
public import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Tensoring a bundle diagram by a bundle

For `X : BDiag A E`, `N : A.Bundle`:
* `X.rten N` tensors on the right, `X.lten N` on the left; similarly
  `BDiag.Hom.rten` etc. on pairs of arrows.
* `X.rAssoc N M`, `X.rUnit`, `X.rBraid N`.

Operations project definitionally to those on bundles. `simp [acproj]`
or reduce manually.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.BDiag
open AC

variable {A : AC} [A.Tensor] {I : Type} {E : I → I → Type}
variable {X Y Z : BDiag A E} {M N P : A.Bundle}

@[implicit_reducible]
def rten (X : BDiag A E) (N : A.Bundle) : BDiag A E where
  obj i := X.obj i ⊗ᵦ N
  map e := X.map e ⊗ₕᵦ N.id

@[acproj] theorem rten_obj (X : BDiag A E) (N : A.Bundle) (i) :
    (X.rten N).obj i = X.obj i ⊗ᵦ N := rfl

@[acproj] theorem rten_map (X : BDiag A E) (N : A.Bundle) {i j} (e : E i j) :
    (X.rten N).map e = X.map e ⊗ₕᵦ N.id := rfl

def Hom.rten (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    X.rten M ⟶ᴰ Y.rten N where
  app i := f.app i ⊗ₕᵦ g
  natural e := by simp [acproj, f.natural e]

def Iso.rten (e : X ≅ᴰ Y) (d : M ≅ᵦ N) :
    X.rten M ≅ᴰ Y.rten N where
  app i := Bundle.Iso.tens (e.app i) d
  natural := (e.hom.rten d.hom).natural

@[simp] theorem Hom.rten_app (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) (i) :
    (f.rten g).app i = f.app i ⊗ₕᵦ g := rfl

@[simp] theorem Iso.rten_app (e : X ≅ᴰ Y) (d : M ≅ᵦ N) (i) :
    (e.rten d).app i = Bundle.Iso.tens (e.app i) d := rfl

@[simp] theorem Iso.rten_hom (e : X ≅ᴰ Y) (d : M ≅ᵦ N) :
    (e.rten d).hom = e.hom.rten d.hom := rfl

@[simp] theorem id_rten_id (X : BDiag A E) (N : A.Bundle) :
    X.id.rten N.id = (X.rten N).id :=
  Hom.ext fun _ => Bundle.id_tens_id _ _

namespace Hom

@[simp] theorem rten_comp_rten (f' : Y ⟶ᴰ Z) (g' : N ⟶ᵦ P)
    (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    f'.rten g' ∘ᴰ f.rten g = (f' ∘ᴰ f).rten (g' ∘ᵦ g) :=
  Hom.ext fun _ => Bundle.Hom.tens_comp_tens _ _ _ _

theorem add_rten (f f' : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    (f + f').rten g = f.rten g + f'.rten g := by
  ext1 i
  simp [Bundle.Hom.add_tens]

theorem rten_add (f : X ⟶ᴰ Y) (g g' : M ⟶ᵦ N) :
    f.rten (g + g') = f.rten g + f.rten g' := by
  ext1 i
  simp [Bundle.Hom.tens_add]

@[simp] theorem zero_rten (g : M ⟶ᵦ N) : (0 : X ⟶ᴰ Y).rten g = 0 := by
  ext1 i; simp

@[simp] theorem rten_zero (f : X ⟶ᴰ Y) : f.rten (0 : M ⟶ᵦ N) = 0 := by
  ext1 i; simp

def rtenAdd : (X ⟶ᴰ Y) →+ (M ⟶ᵦ N) →+ (X.rten M ⟶ᴰ Y.rten N) where
  toFun f := ⟨⟨f.rten, f.rten_zero⟩, f.rten_add⟩
  map_zero' := AddMonoidHom.ext zero_rten
  map_add' _ _ := AddMonoidHom.ext (add_rten _ _)

@[simp] theorem rtenAdd_apply (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    rtenAdd f g = f.rten g := rfl

end Hom

@[simp] theorem Iso.refl_rten_refl (X : BDiag A E) (N : A.Bundle) :
    (refl X).rten (Bundle.Iso.refl N) = refl (X.rten N) :=
  Iso.ext fun _ => Bundle.Iso.refl_tens_refl _ _

@[simp] theorem Iso.rten_trans_rten (e : X ≅ᴰ Y) (d : M ≅ᵦ N)
    (e' : Y ≅ᴰ Z) (d' : N ≅ᵦ P) :
    (e.rten d).trans (e'.rten d') = (e.trans e').rten (d.trans d') :=
  Iso.ext fun _ => (Bundle.Iso.trans_tens _ _ _ _).symm

@[simp] theorem Iso.rten_symm (e : X ≅ᴰ Y) (d : M ≅ᵦ N) :
    (e.rten d).symm = e.symm.rten d.symm :=
  Iso.ext fun _ => Bundle.Iso.tens_symm _ _

@[simp] theorem rho_rten {pr : Set Nat.Primes} (X : RDiag A pr) (N : A.Bundle) :
    (X.rten N).rho = X.rho * N.rank :=
  Bundle.rank_tens (X.tape 1) N

@[implicit_reducible]
def lten (X : BDiag A E) (N : A.Bundle) : BDiag A E where
  obj i := N ⊗ᵦ X.obj i
  map e := N.id ⊗ₕᵦ X.map e

@[acproj] theorem lten_obj (X : BDiag A E) (N : A.Bundle) (i) :
    (X.lten N).obj i = N ⊗ᵦ X.obj i := rfl

@[acproj] theorem lten_map (X : BDiag A E) (N : A.Bundle) {i j} (e : E i j) :
    (X.lten N).map e = N.id ⊗ₕᵦ X.map e := rfl

def Hom.lten (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    X.lten M ⟶ᴰ Y.lten N where
  app i := g ⊗ₕᵦ f.app i
  natural e := by simp [acproj, f.natural e]

def Iso.lten (e : X ≅ᴰ Y) (d : M ≅ᵦ N) :
    X.lten M ≅ᴰ Y.lten N where
  app i := Bundle.Iso.tens d (e.app i)
  natural := (e.hom.lten d.hom).natural

@[simp] theorem Hom.lten_app (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) (i) :
    (f.lten g).app i = g ⊗ₕᵦ f.app i := rfl

@[simp] theorem Iso.lten_app (e : X ≅ᴰ Y) (d : M ≅ᵦ N) (i) :
    (e.lten d).app i = Bundle.Iso.tens d (e.app i) := rfl

@[simp] theorem Iso.lten_hom (e : X ≅ᴰ Y) (d : M ≅ᵦ N) :
    (e.lten d).hom = e.hom.lten d.hom := rfl

@[simp] theorem id_lten_id (X : BDiag A E) (N : A.Bundle) :
    X.id.lten N.id = (X.lten N).id :=
  Hom.ext fun _ => Bundle.id_tens_id _ _

namespace Hom

@[simp] theorem lten_comp_lten (f' : Y ⟶ᴰ Z) (g' : N ⟶ᵦ P)
    (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    f'.lten g' ∘ᴰ f.lten g = (f' ∘ᴰ f).lten (g' ∘ᵦ g) :=
  Hom.ext fun _ => Bundle.Hom.tens_comp_tens _ _ _ _

theorem add_lten (f f' : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    (f + f').lten g = f.lten g + f'.lten g := by
  ext1 i
  simp [Bundle.Hom.tens_add]

theorem lten_add (f : X ⟶ᴰ Y) (g g' : M ⟶ᵦ N) :
    f.lten (g + g') = f.lten g + f.lten g' := by
  ext1 i
  simp [Bundle.Hom.add_tens]

@[simp] theorem zero_lten (g : M ⟶ᵦ N) : (0 : X ⟶ᴰ Y).lten g = 0 := by
  ext1 i; simp

@[simp] theorem lten_zero (f : X ⟶ᴰ Y) : f.lten (0 : M ⟶ᵦ N) = 0 := by
  ext1 i; simp

def ltenAdd : (X ⟶ᴰ Y) →+ (M ⟶ᵦ N) →+ (X.lten M ⟶ᴰ Y.lten N) where
  toFun f := ⟨⟨f.lten, f.lten_zero⟩, f.lten_add⟩
  map_zero' := AddMonoidHom.ext zero_lten
  map_add' _ _ := AddMonoidHom.ext (add_lten _ _)

@[simp] theorem ltenAdd_apply (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    ltenAdd f g = f.lten g := rfl

end Hom

@[simp] theorem Iso.refl_lten_refl (X : BDiag A E) (N : A.Bundle) :
    (refl X).lten (Bundle.Iso.refl N) = refl (X.lten N) :=
  Iso.ext fun _ => Bundle.Iso.refl_tens_refl _ _

@[simp] theorem Iso.lten_trans_lten (e : X ≅ᴰ Y) (d : M ≅ᵦ N)
    (e' : Y ≅ᴰ Z) (d' : N ≅ᵦ P) :
    (e.lten d).trans (e'.lten d') = (e.trans e').lten (d.trans d') :=
  Iso.ext fun _ => (Bundle.Iso.trans_tens _ _ _ _).symm

@[simp] theorem Iso.lten_symm (e : X ≅ᴰ Y) (d : M ≅ᵦ N) :
    (e.lten d).symm = e.symm.lten d.symm :=
  Iso.ext fun _ => Bundle.Iso.tens_symm _ _

@[simp] theorem rho_lten {pr : Set Nat.Primes} (X : RDiag A pr) (N : A.Bundle) :
    (X.lten N).rho = N.rank * X.rho :=
  Bundle.rank_tens N (X.tape 1)

/-! ## Coherence isomorphisms -/

def rAssoc (X : BDiag A E) (M N : A.Bundle) :
    (X.rten M).rten N ≅ᴰ X.rten (M ⊗ᵦ N) where
  app i := (X.obj i).assoc M N
  natural e := by
    simpa [acproj] using Bundle.assoc_nat (X.map e) M.id N.id

@[simp] theorem rAssoc_app (X : BDiag A E) (M N : A.Bundle) (i) :
    (X.rAssoc M N).app i = (X.obj i).assoc M N := rfl

def lAssoc (X : BDiag A E) (M N : A.Bundle) :
    X.lten (M ⊗ᵦ N) ≅ᴰ (X.lten N).lten M where
  app i := M.assoc N (X.obj i)
  natural e := by
    simpa [acproj] using Bundle.assoc_nat M.id N.id (X.map e)

@[simp] theorem lAssoc_app (X : BDiag A E) (M N : A.Bundle) (i) :
    (X.lAssoc M N).app i = M.assoc N (X.obj i) := rfl

def mAssoc (X : BDiag A E) (M N : A.Bundle) :
    (X.lten M).rten N ≅ᴰ (X.rten N).lten M where
  app i := M.assoc (X.obj i) N
  natural e := Bundle.assoc_nat M.id (X.map e) N.id

@[simp] theorem mAssoc_app (X : BDiag A E) (M N : A.Bundle) (i) :
    (X.mAssoc M N).app i = M.assoc (X.obj i) N := rfl

def rUnit (X : BDiag A E) : X.rten A.unit ≅ᴰ X where
  app i := (X.obj i).unitRight
  natural e := Bundle.unitRight_nat (X.map e)

@[simp] theorem rUnit_app (X : BDiag A E) (i) :
    X.rUnit.app i = (X.obj i).unitRight := rfl

def lUnit (X : BDiag A E) : X.lten A.unit ≅ᴰ X where
  app i := (X.obj i).unitLeft
  natural e := Bundle.unitLeft_nat (X.map e)

@[simp] theorem lUnit_app (X : BDiag A E) (i) :
    X.lUnit.app i = (X.obj i).unitLeft := rfl

def rBraid (X : BDiag A E) (N : A.Bundle) : X.rten N ≅ᴰ X.lten N where
  app i := (X.obj i).braid N
  natural e := Bundle.braid_nat (X.map e) N.id

@[simp] theorem rBraid_app (X : BDiag A E) (N : A.Bundle) (i) :
    (X.rBraid N).app i = (X.obj i).braid N := rfl

def lBraid (X : BDiag A E) (N : A.Bundle) : X.lten N ≅ᴰ X.rten N where
  app i := N.braid (X.obj i)
  natural e := Bundle.braid_nat N.id (X.map e)

@[simp] theorem lBraid_app (X : BDiag A E) (N : A.Bundle) (i) :
    (X.lBraid N).app i = N.braid (X.obj i) := rfl

variable {M' N' : A.Bundle}

theorem rAssoc_nat (f : X ⟶ᴰ Y) (g : M ⟶ᵦ M') (h : N ⟶ᵦ N') :
    (Y.rAssoc M' N').hom ∘ᴰ (f.rten g).rten h =
      f.rten (g ⊗ₕᵦ h) ∘ᴰ (X.rAssoc M N).hom :=
  Hom.ext fun i => Bundle.assoc_nat (f.app i) g h

theorem lAssoc_nat (f : X ⟶ᴰ Y) (g : M ⟶ᵦ M') (h : N ⟶ᵦ N') :
    (Y.lAssoc M' N').hom ∘ᴰ f.lten (g ⊗ₕᵦ h) =
      (f.lten h).lten g ∘ᴰ (X.lAssoc M N).hom :=
  Hom.ext fun i => Bundle.assoc_nat g h (f.app i)

theorem mAssoc_nat (f : X ⟶ᴰ Y) (g : M ⟶ᵦ M') (h : N ⟶ᵦ N') :
    (Y.mAssoc M' N').hom ∘ᴰ (f.lten g).rten h =
      (f.rten h).lten g ∘ᴰ (X.mAssoc M N).hom :=
  Hom.ext fun i => Bundle.assoc_nat g (f.app i) h

theorem rUnit_nat (f : X ⟶ᴰ Y) :
    Y.rUnit.hom ∘ᴰ f.rten A.unit.id = f ∘ᴰ X.rUnit.hom :=
  Hom.ext fun i => Bundle.unitRight_nat (f.app i)

theorem lUnit_nat (f : X ⟶ᴰ Y) :
    Y.lUnit.hom ∘ᴰ f.lten A.unit.id = f ∘ᴰ X.lUnit.hom :=
  Hom.ext fun i => Bundle.unitLeft_nat (f.app i)

theorem rBraid_nat (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    (Y.rBraid N).hom ∘ᴰ f.rten g = f.lten g ∘ᴰ (X.rBraid M).hom :=
  Hom.ext fun i => Bundle.braid_nat (f.app i) g

theorem lBraid_nat (f : X ⟶ᴰ Y) (g : M ⟶ᵦ N) :
    (Y.lBraid N).hom ∘ᴰ f.lten g = f.rten g ∘ᴰ (X.lBraid M).hom :=
  Hom.ext fun i => Bundle.braid_nat g (f.app i)

theorem rBraid_symm : (X.rBraid N).symm = X.lBraid N :=
  Iso.ext fun i => Bundle.braid_symm (X.obj i) N

theorem lBraid_symm : (X.lBraid N).symm = X.rBraid N :=
  Iso.ext fun i => Bundle.braid_symm N (X.obj i)

end OAI.NumberTheory.BSD.BDiag
