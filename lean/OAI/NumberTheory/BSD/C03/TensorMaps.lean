module

public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C03.ProjAttr
public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Binary bundle tensor on morphisms; coherence maps

As for objects, both projections are definitionally the respective
operations at the stage level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle

open ShaFiniteness Stage

section
variable (A : AC) [A.Tensor]

@[acproj] theorem unit_obj : A.unit.obj = A.C.unit := rfl
@[acproj] theorem unit_fiber : A.unit.fiber = A.G.unit := rfl
@[acproj] theorem unit_link : A.unit.link = A.η.unitLink := rfl

variable {A} (X Y : A.Bundle)

@[acproj] theorem tens_obj : (X ⊗ᵦ Y).obj = X.obj ⊗ₒ Y.obj := rfl
@[acproj] theorem tens_fiber : (X ⊗ᵦ Y).fiber = X.fiber ⊗ₒ Y.fiber := rfl
@[acproj] theorem tens_link : (X ⊗ᵦ Y).link = X.link.tens Y.link := rfl

end

variable {A : AC} [A.Tensor]
variable {X X' X'' Y Y' Y'' Z Z' : A.Bundle}

def Hom.tens (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    X ⊗ᵦ Y ⟶ᵦ X' ⊗ᵦ Y' where
  obj := f.obj ⊗ₕ g.obj
  fiber := f.fiber ⊗ₕ g.fiber
  comm := f.comm.tens g.comm

infixr:72 " ⊗ₕᵦ " => BSD.AC.Bundle.Hom.tens

def Iso.tens (e : X ≅ᵦ X') (f : Y ≅ᵦ Y') : X ⊗ᵦ Y ≅ᵦ X' ⊗ᵦ Y' where
  obj := e.obj.tens f.obj
  fiber := e.fiber.tens f.fiber
  comm := e.comm.tens f.comm

@[simp] theorem Hom.tens_obj (e : X ⟶ᵦ X') (f : Y ⟶ᵦ Y') :
    (e.tens f).obj = e.obj.tens f.obj := rfl
@[simp] theorem Hom.tens_fiber (e : X ⟶ᵦ X') (f : Y ⟶ᵦ Y') :
    (e.tens f).fiber = e.fiber.tens f.fiber := rfl

@[simp] theorem Iso.tens_obj (e : X ≅ᵦ X') (f : Y ≅ᵦ Y') :
    (e.tens f).obj = e.obj.tens f.obj := rfl
@[simp] theorem Iso.tens_fiber (e : X ≅ᵦ X') (f : Y ≅ᵦ Y') :
    (e.tens f).fiber = e.fiber.tens f.fiber := rfl

def assoc (X Y Z : A.Bundle) : (X ⊗ᵦ Y) ⊗ᵦ Z ≅ᵦ X ⊗ᵦ Y ⊗ᵦ Z where
  obj := Obj.assoc X.obj Y.obj Z.obj
  fiber := Obj.assoc X.fiber Y.fiber Z.fiber
  comm := AddFun.Link.rel_assoc X.link Y.link Z.link

@[simp] theorem assoc_obj (X Y Z : A.Bundle) :
    (assoc X Y Z).obj = Obj.assoc X.obj Y.obj Z.obj := rfl
@[simp] theorem assoc_fiber (X Y Z : A.Bundle) :
    (assoc X Y Z).fiber = Obj.assoc X.fiber Y.fiber Z.fiber := rfl

def braid (X Y : A.Bundle) : X ⊗ᵦ Y ≅ᵦ Y ⊗ᵦ X where
  obj := Obj.braid X.obj Y.obj
  fiber := Obj.braid X.fiber Y.fiber
  comm := AddFun.Link.rel_braid X.link Y.link

@[simp] theorem braid_obj (X Y : A.Bundle) :
    (braid X Y).obj = Obj.braid X.obj Y.obj := rfl
@[simp] theorem braid_fiber (X Y : A.Bundle) :
    (braid X Y).fiber = Obj.braid X.fiber Y.fiber := rfl

def unitLeft (X : A.Bundle) : A.unit ⊗ᵦ X ≅ᵦ X where
  obj := Obj.unitLeft X.obj
  fiber := Obj.unitLeft X.fiber
  comm := AddFun.Link.rel_unitLeft X.link

@[simp] theorem unitLeft_obj (X : A.Bundle) :
    (unitLeft X).obj = Obj.unitLeft X.obj := rfl
@[simp] theorem unitLeft_fiber (X : A.Bundle) :
    (unitLeft X).fiber = Obj.unitLeft X.fiber := rfl

def unitRight (X : A.Bundle) : X ⊗ᵦ A.unit ≅ᵦ X where
  obj := Obj.unitRight X.obj
  fiber := Obj.unitRight X.fiber
  comm := AddFun.Link.rel_unitRight X.link

@[simp] theorem unitRight_obj (X : A.Bundle) :
    (unitRight X).obj = Obj.unitRight X.obj := rfl
@[simp] theorem unitRight_fiber (X : A.Bundle) :
    (unitRight X).fiber = Obj.unitRight X.fiber := rfl

/-! The following API mirrors `BSD.Cat.Tensor` and `BSD.Cat.TensorBasic`. -/

@[simp] theorem id_tens_id (X Y : A.Bundle) : X.id ⊗ₕᵦ Y.id = (X ⊗ᵦ Y).id :=
  Hom.ext (Stage.Tensor.map_id X.obj Y.obj)

theorem Hom.tens_comp (f' : X' ⟶ᵦ X'') (f : X ⟶ᵦ X') (g' : Y' ⟶ᵦ Y'') (g : Y ⟶ᵦ Y') :
    (f' ∘ᵦ f) ⊗ₕᵦ (g' ∘ᵦ g) = f' ⊗ₕᵦ g' ∘ᵦ f ⊗ₕᵦ g :=
  Hom.ext (Stage.Tensor.map_comp f'.obj f.obj g'.obj g.obj)

theorem Hom.add_tens (f f' : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    (f + f') ⊗ₕᵦ g = f ⊗ₕᵦ g + f' ⊗ₕᵦ g :=
  Hom.ext (Stage.Tensor.add_map f.obj f'.obj g.obj)

theorem Hom.tens_add (f : X ⟶ᵦ X') (g g' : Y ⟶ᵦ Y') :
    f ⊗ₕᵦ (g + g') = f ⊗ₕᵦ g + f ⊗ₕᵦ g' :=
  Hom.ext (Stage.Tensor.map_add f.obj g.obj g'.obj)

theorem assoc_nat (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') (h : Z ⟶ᵦ Z') :
    (assoc X' Y' Z').hom ∘ᵦ (f ⊗ₕᵦ g) ⊗ₕᵦ h = f ⊗ₕᵦ g ⊗ₕᵦ h ∘ᵦ (assoc X Y Z).hom :=
  Hom.ext (Stage.Tensor.assoc_nat f.obj g.obj h.obj)

theorem braid_nat (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    (braid X' Y').hom ∘ᵦ f ⊗ₕᵦ g = g ⊗ₕᵦ f ∘ᵦ (braid X Y).hom :=
  Hom.ext (Stage.Tensor.braid_nat f.obj g.obj)

theorem unitLeft_nat (f : X ⟶ᵦ X') :
    (unitLeft X').hom ∘ᵦ A.unit.id ⊗ₕᵦ f = f ∘ᵦ (unitLeft X).hom :=
  Hom.ext (Stage.Tensor.unitLeft_nat f.obj)

theorem unitRight_nat (f : X ⟶ᵦ X') :
    (unitRight X').hom ∘ᵦ f ⊗ₕᵦ A.unit.id = f ∘ᵦ (unitRight X).hom :=
  Hom.ext (Stage.Tensor.unitRight_nat f.obj)

theorem pentagon (W X Y Z : A.Bundle) :
    W.id ⊗ₕᵦ (assoc X Y Z).hom ∘ᵦ (assoc W (X ⊗ᵦ Y) Z).hom ∘ᵦ (assoc W X Y).hom ⊗ₕᵦ Z.id =
      (assoc W X (Y ⊗ᵦ Z)).hom ∘ᵦ (assoc (W ⊗ᵦ X) Y Z).hom :=
  Hom.ext (Stage.Tensor.pentagon W.obj X.obj Y.obj Z.obj)

theorem triangle (X Y : A.Bundle) :
    X.id ⊗ₕᵦ (unitLeft Y).hom ∘ᵦ (assoc X A.unit Y).hom =
      (unitRight X).hom ⊗ₕᵦ Y.id :=
  Hom.ext (Stage.Tensor.triangle X.obj Y.obj)

@[simp] theorem braid_braid (X Y : A.Bundle) :
    (braid Y X).hom ∘ᵦ (braid X Y).hom = (X ⊗ᵦ Y).id :=
  Hom.ext (Stage.Tensor.symmetry X.obj Y.obj)

theorem hexagon (X Y Z : A.Bundle) :
    (assoc Y Z X).hom ∘ᵦ (braid X (Y ⊗ᵦ Z)).hom ∘ᵦ (assoc X Y Z).hom =
      Y.id ⊗ₕᵦ (braid X Z).hom ∘ᵦ (assoc Y X Z).hom ∘ᵦ (braid X Y).hom ⊗ₕᵦ Z.id :=
  Hom.ext (Stage.Tensor.hexagon X.obj Y.obj Z.obj)

variable {ι : Type*}

namespace Hom

@[simp] theorem zero_tens (g : Y ⟶ᵦ Y') :
    (0 : X ⟶ᵦ X') ⊗ₕᵦ g = 0 := by
  simpa using (add_tens (0 : X ⟶ᵦ X') 0 g).symm

@[simp] theorem tens_zero (f : X ⟶ᵦ X') :
    f ⊗ₕᵦ (0 : Y ⟶ᵦ Y') = 0 := by
  simpa using (tens_add f (0 : Y ⟶ᵦ Y') 0).symm

/-- Bilinear version of `⊗ₕᵦ`. -/
def tensAdd :
    (X ⟶ᵦ X') →+ (Y ⟶ᵦ Y') →+ (X ⊗ᵦ Y ⟶ᵦ X' ⊗ᵦ Y') where
  toFun f := ⟨⟨fun g => f ⊗ₕᵦ g, tens_zero f⟩, tens_add f⟩
  map_zero' := AddMonoidHom.ext (fun g => zero_tens g)
  map_add' f f' := AddMonoidHom.ext (fun g => add_tens f f' g)

@[simp] theorem tensAdd_apply (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    tensAdd f g = f ⊗ₕᵦ g := rfl

@[simp] theorem neg_tens (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    (-f) ⊗ₕᵦ g = -(f ⊗ₕᵦ g) :=
  map_neg (tensAdd.flip g) f

@[simp] theorem tens_neg (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    f ⊗ₕᵦ (-g) = -(f ⊗ₕᵦ g) :=
  map_neg (tensAdd f) g

theorem sub_tens (f f' : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    (f - f') ⊗ₕᵦ g = (f ⊗ₕᵦ g) - (f' ⊗ₕᵦ g) :=
  map_sub (tensAdd.flip g) f f'

theorem tens_sub (f : X ⟶ᵦ X') (g g' : Y ⟶ᵦ Y') :
    f ⊗ₕᵦ (g - g') = (f ⊗ₕᵦ g) - (f ⊗ₕᵦ g') :=
  map_sub (tensAdd f) g g'

theorem sum_tens (s : Finset ι) (f : ι → X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    (∑ i ∈ s, f i) ⊗ₕᵦ g = ∑ i ∈ s, f i ⊗ₕᵦ g :=
  map_sum (tensAdd.flip g) f s

theorem tens_sum (f : X ⟶ᵦ X') (s : Finset ι) (g : ι → Y ⟶ᵦ Y') :
    f ⊗ₕᵦ (∑ i ∈ s, g i) = ∑ i ∈ s, f ⊗ₕᵦ g i :=
  map_sum (tensAdd f) g s

@[simp] theorem tens_comp_tens (f' : X' ⟶ᵦ X'') (g' : Y' ⟶ᵦ Y'')
    (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    f' ⊗ₕᵦ g' ∘ᵦ f ⊗ₕᵦ g = (f' ∘ᵦ f) ⊗ₕᵦ (g' ∘ᵦ g) :=
  (tens_comp f' f g' g).symm

theorem tens_comp_tens_assoc {W : A.Bundle} (f' : X' ⟶ᵦ X'') (g' : Y' ⟶ᵦ Y'')
    (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') (h : W ⟶ᵦ X ⊗ᵦ Y) :
    f' ⊗ₕᵦ g' ∘ᵦ f ⊗ₕᵦ g ∘ᵦ h = (f' ∘ᵦ f) ⊗ₕᵦ (g' ∘ᵦ g) ∘ᵦ h := by
  rw [← comp_assoc, tens_comp_tens]

/-- Apply first f then g. -/
theorem tens_fg (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    f ⊗ₕᵦ g = X'.id ⊗ₕᵦ g ∘ᵦ f ⊗ₕᵦ Y.id := by simp

/-- Apply first g then f. -/
theorem tens_gf (f : X ⟶ᵦ X') (g : Y ⟶ᵦ Y') :
    f ⊗ₕᵦ g = f ⊗ₕᵦ Y'.id ∘ᵦ X.id ⊗ₕᵦ g := by simp

end Hom

@[simp] theorem Iso.tens_hom (a : X ≅ᵦ X') (b : Y ≅ᵦ Y') :
    (a.tens b).hom = a.hom ⊗ₕᵦ b.hom := rfl

@[simp] theorem Iso.refl_tens_refl (X Y : A.Bundle) :
    (Iso.refl X).tens (Iso.refl Y) = Iso.refl (X ⊗ᵦ Y) :=
  Iso.ext (Obj.Iso.refl_tens_refl X.obj Y.obj)

theorem Iso.trans_tens (a : X ≅ᵦ X') (a' : X' ≅ᵦ X'') (b : Y ≅ᵦ Y') (b' : Y' ≅ᵦ Y'') :
    (a.trans a').tens (b.trans b') = (a.tens b).trans (a'.tens b') :=
  Iso.ext (Obj.Iso.trans_tens a.obj a'.obj b.obj b'.obj)

@[simp] theorem Iso.tens_symm (a : X ≅ᵦ X') (b : Y ≅ᵦ Y') :
    (a.tens b).symm = a.symm.tens b.symm :=
  Iso.ext (Obj.Iso.tens_symm a.obj b.obj)

@[simp] theorem braid_symm (X Y : A.Bundle) : (braid X Y).symm = braid Y X :=
  Iso.ext (Obj.braid_symm X.obj Y.obj)

theorem gen_tens (X X' Y Y' : A.Bundle) (f : X.obj ⟶ₒ X'.obj) (g : Y.obj ⟶ₒ Y'.obj) :
    (X ⊗ᵦ Y).gen (X' ⊗ᵦ Y') (f ⊗ₕ g) = X.gen X' f ⊗ₕ Y.gen Y' g :=
  (X.ofObj X' f ⊗ₕᵦ Y.ofObj Y' g).gen_obj

theorem genIso_tens (X X' Y Y' : A.Bundle) (f : X.obj ≅ₒ X'.obj) (g : Y.obj ≅ₒ Y'.obj) :
    (X ⊗ᵦ Y).genIso (X' ⊗ᵦ Y') (f.tens g) = (X.genIso X' f).tens (Y.genIso Y' g) :=
  ((X.ofIso X' f).tens (Y.ofIso Y' g)).genIso_obj

theorem Integral.tens {f : X.fiber ⟶ₒ X'.fiber} {g : Y.fiber ⟶ₒ Y'.fiber}
    (hf : X.Integral X' f) (hg : Y.Integral Y' g) :
    (X ⊗ᵦ Y).Integral (X' ⊗ᵦ Y') (f ⊗ₕ g) := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  exact ⟨_, gen_tens X X' Y Y' f g⟩

end OAI.NumberTheory.BSD.AC.Bundle
