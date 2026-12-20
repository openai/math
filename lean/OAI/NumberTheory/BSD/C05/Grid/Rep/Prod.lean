module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Pi

/-!
# Binary products of diagrams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Rep
open ShaFiniteness Stage

variable {Q : Shape} {C : Stage}
variable (D E : Rep Q C)

@[implicit_reducible]
def prod : Rep Q C where
  obj i := D.obj i ×ₒ E.obj i
  map a h := (D.map a h).prodMap (E.map a h)
  map_one i := by rw [D.map_one, E.map_one]; rfl
  map_mul h g := by rw [D.map_mul h g, E.map_mul h g]; rfl

lemma prod_obj (i) : (D.prod E).obj i = (D.obj i ×ₒ E.obj i) := rfl

lemma prod_map {i j} (a) (h : Q.Has i a j) :
    (D.prod E).map a h = (D.map a h).prodMap (E.map a h) := rfl

def fst : D.prod E ⟶ᵣ D where
  app i := (D.obj i).fst (E.obj i)
  naturality _ _ := rfl

def snd : D.prod E ⟶ᵣ E where
  app i := (D.obj i).snd (E.obj i)
  naturality _ _ := rfl

lemma fst_app (i) : (D.fst E).app i = (D.obj i).fst (E.obj i) := rfl
lemma snd_app (i) : (D.snd E).app i = (D.obj i).snd (E.obj i) := rfl

namespace Hom

variable {D E} {F G : Rep Q C}

def prod (φ : F ⟶ᵣ D) (ψ : F ⟶ᵣ E) : F ⟶ᵣ D.prod E where
  app i := (φ.app i).prod (ψ.app i)
  naturality a h := Obj.Hom.ext fun x =>
    Prod.ext (φ.naturality_apply a h x) (ψ.naturality_apply a h x)

lemma prod_app (φ : F ⟶ᵣ D) (ψ : F ⟶ᵣ E) (i) :
    (φ.prod ψ).app i = (φ.app i).prod (ψ.app i) := rfl

@[simp] lemma fst_prod (φ : F ⟶ᵣ D) (ψ : F ⟶ᵣ E) : (D.fst E).comp (φ.prod ψ) = φ := rfl
@[simp] lemma snd_prod (φ : F ⟶ᵣ D) (ψ : F ⟶ᵣ E) : (D.snd E).comp (φ.prod ψ) = ψ := rfl

lemma prod_ext {φ ψ : F ⟶ᵣ D.prod E} (h : (D.fst E).comp φ = (D.fst E).comp ψ)
    (g : (D.snd E).comp φ = (D.snd E).comp ψ) : φ = ψ :=
  congrArg₂ prod h g

def prodMap (φ : F ⟶ᵣ D) (ψ : G ⟶ᵣ E) : F.prod G ⟶ᵣ D.prod E :=
  (φ.comp (F.fst G)).prod (ψ.comp (F.snd G))

lemma prodMap_app (φ : F ⟶ᵣ D) (ψ : G ⟶ᵣ E) (i) :
    (φ.prodMap ψ).app i = (φ.app i).prodMap (ψ.app i) := rfl

end Hom

def inl : D ⟶ᵣ D.prod E := D.id.prod 0
def inr : E ⟶ᵣ D.prod E := Hom.prod 0 E.id

lemma inl_app (i) : (D.inl E).app i = (D.obj i).inl (E.obj i) := rfl
lemma inr_app (i) : (D.inr E).app i = (D.obj i).inr (E.obj i) := rfl

@[simp] lemma fst_inl : (D.fst E).comp (D.inl E) = D.id := rfl
@[simp] lemma fst_inr : (D.fst E).comp (D.inr E) = 0 := rfl
@[simp] lemma snd_inl : (D.snd E).comp (D.inl E) = 0 := rfl
@[simp] lemma snd_inr : (D.snd E).comp (D.inr E) = E.id := rfl

lemma inl_fst_add_inr_snd :
    (D.inl E).comp (D.fst E) + (D.inr E).comp (D.snd E) = (D.prod E).id :=
  Hom.ext_app fun _ => Obj.Hom.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2)

def piBool (A : Bool → Rep Q C) : pi A ≅ᵣ (A false).prod (A true) :=
  ((eval A false).prod (eval A true)).iso (by
    intro j
    change Function.Bijective (fun x : (i : Bool) → (A i).obj j => (x false, x true))
    constructor
    · intro x y h
      exact funext (Bool.rec (congrArg Prod.fst h) (congrArg Prod.snd h))
    · exact fun (x, y) => ⟨Bool.rec x y, rfl⟩)

variable {D E}

def Iso.prod {F G : Rep Q C} (e : D ≅ᵣ F) (f : E ≅ᵣ G) : D.prod E ≅ᵣ F.prod G :=
  (e.hom.prodMap f.hom).iso fun i =>
    ((e.app i).toEquiv.prodCongr (f.app i).toEquiv).bijective

@[implicit_reducible]
def Cut.prod (U : D.Cut) (V : E.Cut) : (D.prod E).Cut :=
  (D.fst E).comap U ⊓ (D.snd E).comap V

lemma Cut.prod_app (U : D.Cut) (V : E.Cut) (i) :
    (U.prod V).app i = (U.app i).prod (V.app i) := rfl

@[implicit_reducible]
def zero (Q : Shape) (C : Stage) : Rep Q C := pi (fun i : Empty => i.elim)

instance zero_subsingleton (i) : Subsingleton ((zero Q C).obj i) :=
  ⟨fun _ _ => funext fun j => j.elim⟩

end OAI.NumberTheory.BSD.C05.Rep
