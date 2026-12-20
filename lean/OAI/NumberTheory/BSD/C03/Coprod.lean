module

public import OAI.NumberTheory.BSD.C03.Ops
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.Cat.Mat.Link

/-!
# Maps out of bundle biproducts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AC.Bundle.Hom
open ShaFiniteness Stage

variable {A : AC} {B B' D D' E W : A.Bundle}

def desc (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) : B ×ᵦ D ⟶ᵦ E where
  obj := f.obj.desc g.obj
  fiber := f.fiber.desc g.fiber
  comm := by exact f.comm.desc g.comm

@[simp] theorem desc_obj (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) : (f.desc g).obj = f.obj.desc g.obj := rfl
@[simp] theorem desc_fiber (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) : (f.desc g).fiber = f.fiber.desc g.fiber := rfl

theorem desc_eq (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) :
    f.desc g = f ∘ᵦ B.fst D + g ∘ᵦ B.snd D := rfl

@[simp] theorem desc_inl (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) :
    f.desc g ∘ᵦ B.inl D = f :=
  Hom.ext (Obj.Hom.desc_inl ..)

@[simp] theorem desc_inr (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) :
    f.desc g ∘ᵦ B.inr D = g :=
  Hom.ext (Obj.Hom.desc_inr ..)

@[simp] theorem desc_inl_inr :
    (B.inl D).desc (B.inr D) = (B ×ᵦ D).id :=
  Hom.ext (Obj.Hom.desc_inl_inr ..)

theorem comp_desc (h : E ⟶ᵦ W) (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) :
    h ∘ᵦ f.desc g = (h ∘ᵦ f).desc (h ∘ᵦ g) :=
  Hom.ext (Obj.Hom.comp_desc ..)

theorem desc_prod (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) (h : W ⟶ᵦ B) (k : W ⟶ᵦ D) :
    f.desc g ∘ᵦ h.prod k = f ∘ᵦ h + g ∘ᵦ k := rfl

theorem desc_prodMap (f : B ⟶ᵦ E) (g : D ⟶ᵦ E) (h : B' ⟶ᵦ B) (k : D' ⟶ᵦ D) :
    f.desc g ∘ᵦ h.prodMap k = (f ∘ᵦ h).desc (g ∘ᵦ k) := rfl

variable {ι : Type} {X X' : ι → A.Bundle}

section
variable [Finite ι]

def descPi (f : ∀ i, X i ⟶ᵦ E) : Bundle.pi X ⟶ᵦ E where
  obj := Obj.Hom.descPi fun i => (f i).obj
  fiber := Obj.Hom.descPi fun i => (f i).fiber
  comm := by exact AddFun.Link.rel_descPi fun i => (f i).comm

@[simp] theorem descPi_obj (f : ∀ i, X i ⟶ᵦ E) :
    (descPi f).obj = Obj.Hom.descPi fun i => (f i).obj := rfl
@[simp] theorem descPi_fiber (f : ∀ i, X i ⟶ᵦ E) :
    (descPi f).fiber = Obj.Hom.descPi fun i => (f i).fiber := rfl

@[simp] theorem descPi_comp_single [DecidableEq ι] (f : ∀ i, X i ⟶ᵦ E) (i) :
    descPi f ∘ᵦ single X i = f i :=
  Hom.ext (Obj.Hom.descPi_comp_single (fun j => (f j).obj) i)

@[simp] theorem descPi_single_eq_id [DecidableEq ι] :
    descPi (single X) = (Bundle.pi X).id :=
  Hom.ext (Obj.Hom.descPi_single_eq_id _)

theorem comp_descPi (g : E ⟶ᵦ W) (f : ∀ i, X i ⟶ᵦ E) :
    g ∘ᵦ descPi f = descPi (fun i => g ∘ᵦ f i) :=
  Hom.ext (Obj.Hom.comp_descPi _ _)

theorem descPi_piMap (g : ∀ i, X' i ⟶ᵦ E) (f : ∀ i, X i ⟶ᵦ X' i) :
    descPi g ∘ᵦ piMap f = descPi (fun i => g i ∘ᵦ f i) :=
  Hom.ext (Obj.Hom.descPi_piMap _ _)

end

variable [Fintype ι]

theorem descPi_eq (f : ∀ i, X i ⟶ᵦ E) :
    descPi f = ∑ i, f i ∘ᵦ eval X i :=
  Hom.ext (by rw [sum_obj]; exact Obj.Hom.descPi_eq _)

theorem descPi_pi (g : ∀ i, X i ⟶ᵦ E) (f : ∀ i, W ⟶ᵦ X i) :
    descPi g ∘ᵦ pi f = ∑ i, g i ∘ᵦ f i :=
  Hom.ext (by rw [sum_obj]; exact Obj.Hom.descPi_pi _ _)

end OAI.NumberTheory.BSD.AC.Bundle.Hom
