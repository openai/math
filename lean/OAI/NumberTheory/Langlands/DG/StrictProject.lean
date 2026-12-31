module

public import OAI.NumberTheory.Langlands.DG.DGCat.CycleComp
public import OAI.NumberTheory.Langlands.DG.Strict.Trans
import OAI.NumberTheory.Langlands.DG.Quasi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory

def Chain.reverse {A B : Ch} (f : Chain A B) (h : Function.Bijective f) : Chain B A :=
  let e := LinearEquiv.ofBijective f.val h
  { val := e.symm
    deg := by
      intro n y hy
      apply f.deg_of h.injective
      change Deg n (e (e.symm y))
      rwa [e.apply_symm_apply]
    d := by
      intro y
      apply h.injective
      change f (A.d (e.symm y)) = e (e.symm _)
      rw [← f.d,e.apply_symm_apply]
      exact congrArg B.d (e.apply_symm_apply y) }

theorem Chain.reverse_spec {A B : Ch} (f : Chain A B) (h : Function.Bijective f) (y) :
    f (f.reverse h y) = y :=
  (LinearEquiv.ofBijective f.val h).apply_symm_apply y

namespace DGCat

variable (C : DGCat) {X Y : C.Obj}

abbrev projectPre (u : C.Z X Y) (W) := C.preChain u W
abbrev projectPost (u : C.Z X Y) (W) := C.postChain u W

theorem projectPre_bijective {u : C.Z X Y} {W}
    (h : Function.Bijective (C.projectPre u W)) :
    Function.Bijective (fun v : Y ⟶ W => C.π u ≫ v) := by
  have e : (fun v : Y ⟶ W => C.π u ≫ v) = ((C.projectPre u W).homology 0 : _ → _) := by
    funext v
    obtain ⟨v,rfl⟩ := C.π_surjective v
    rfl
  rw [e]
  exact (C.projectPre u W).quasiIso_of_bijective h 0

/-- Strict reflections on each object into each reflection target. -/
structure Projection where
  obj : C.Obj → C.Obj
  unit : ∀ X, C.Z X (obj X)
  bijective (X Y : C.Obj) : Function.Bijective (C.projectPre (unit X) (obj Y))

namespace Projection

variable {C} (p : C.Projection)

def map : Chain (C.hom X Y) (C.hom (p.obj X) (p.obj Y)) :=
  ((C.projectPre (p.unit X) (p.obj Y)).reverse (p.bijective X Y)).comp
    (C.projectPost (p.unit Y) X)

theorem naturality (f : C.hom X Y) :
    C.comp (p.map f) (p.unit X).val = C.comp (p.unit Y).val f :=
  (C.projectPre (p.unit X) _).reverse_spec (p.bijective X Y) _

theorem ext {a b : C.hom (p.obj X) (p.obj Y)}
    (h : C.comp a (p.unit X).val = C.comp b (p.unit X).val) :
    a = b :=
  (p.bijective X Y).injective h

@[instance_reducible]
def strict : Strict C C where
  obj := p.obj
  map := p.map
  map_id _ := p.ext (by rw [naturality,C.comp_id,C.id_comp])
  map_comp _ _ := p.ext (by
    rw [naturality,C.assoc,naturality,← C.assoc (p.map _),naturality,C.assoc])

def trans : Strict.Trans (Strict.id C) p.strict where
  app := p.unit
  nat f := (p.naturality f).symm

def η (X : C.Obj) : X ⟶ p.obj X := C.π (p.unit X)

theorem nat (f : X ⟶ Y) : f ≫ p.η Y = p.η X ≫ p.strict.h.map f := by
  obtain ⟨f,rfl⟩ := C.π_surjective f
  exact p.trans.h.naturality (C.π f) -- id map defeq at π

theorem universal_obj (X Y : C.Obj) :
    Function.Bijective (fun v : p.obj X ⟶ p.obj Y => p.η X ≫ v) :=
  C.projectPre_bijective (p.bijective X Y)

theorem universal (X Y : C.Obj) (h : IsIso (p.η Y)) :
    Function.Bijective (fun v : p.obj X ⟶ Y => p.η X ≫ v) := by
  constructor
  · intro f g e
    erw [← cancel_mono (p.η Y)]
    apply (p.universal_obj X Y).injective
    dsimp only at e ⊢
    erw [← Category.assoc,e,Category.assoc]
  · intro f
    exact ⟨p.strict.h.map f ≫ inv (p.η Y), by
      dsimp only
      erw [← Category.assoc,← nat,Category.assoc,IsIso.hom_inv_id,Category.comp_id]⟩

theorem map_η (X : C.Obj) :
    p.strict.h.map (p.η X) = p.η _ :=
  (p.universal_obj X _).injective (p.nat _).symm

end Projection
end DGCat
end OAI.NumberTheory.Langlands.DG
