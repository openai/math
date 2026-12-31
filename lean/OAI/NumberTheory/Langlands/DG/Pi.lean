module

public import OAI.NumberTheory.Langlands.DG.Cat
public import OAI.NumberTheory.Langlands.DG.Product

/-!
# Products of dg categories

Small (Type-indexed) family. The object type is definitionally a dependent function
type. On morphisms this gives strictly coordinated projections; note its H⁰ category
instance is *not* definitionally Mathlib's category instance on a dependent function
type. When using pointed morphisms, declare objects with the type `(DGCat.pi C).Obj`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v

open CategoryTheory

variable {I : Type}

def Chain.pi {A : Ch} {B : I → Ch} (u : ∀ i, Chain A (B i)) :
    Chain A (Ch.pi B) where
  val := Gr.family (fun i => (u i).val) 0 fun i n _ h =>
    by rw [zero_add]; exact (u i).deg h
  deg h := Gr.deg_pi_iff.mpr fun i => (u i).deg h
  d _ := Gr.pi_ext fun i => (u i).d _

namespace Gr

def family₂ {A B : Gr} {G : I → Gr} (u : ∀ i, A →ₗ[ℚ] B →ₗ[ℚ] G i)
    (h : ∀ i n x, Deg n x → ∀ m y, Deg m y → Deg (n+m) (u i x y)) :
    A →ₗ[ℚ] B →ₗ[ℚ] pi G where
  toFun x := (LinearMap.pi fun i => u i x).codRestrict _ (by
    intro y
    induction x using Gr.induction with
    | pure n x hx =>
      induction y using Gr.induction with
      | pure m y hy => exact semisimple_mem (n+m) (funext fun i => h i _ _ hx _ _ hy)
      | add _ _ p q => rw [map_add]; exact add_mem p q
    | add x x' p q =>
      have : (LinearMap.pi fun i => u i (x+x')) y =
          (LinearMap.pi fun i => u i x) y + (LinearMap.pi fun i => u i x') y := by
        funext i; simp
      rw [this]
      exact add_mem p q)
  map_add' x x' := LinearMap.ext fun y => Gr.pi_ext fun i =>
    show u i (x+x') y = u i x y + u i x' y by rw [map_add]; rfl
  map_smul' r x := LinearMap.ext fun y => Gr.pi_ext fun i =>
    show u i (r • x) y = r • u i x y by rw [map_smul]; rfl

end Gr

namespace DGCat

variable (C : I → DGCat.{u})

/-- Product of a small family of dg categories. -/
def pi : DGCat.{u} where
  Obj := ∀ i, (C i).Obj
  hom X Y := Ch.pi fun i => (C i).hom (X i) (Y i)
  id X := Gr.piMk (fun i => (C i).id (X i)) 0 (fun i => (C i).id_deg _)
  id_deg _ := Gr.deg_piMk ..
  d_id _ := Gr.pi_ext fun i => (C i).d_id _
  comp := Gr.family₂ (fun i => (C i).comp.compl₁₂ (Gr.proj i) (Gr.proj i))
    (fun i _ _ hg _ _ hf => (C i).comp_deg (hg.proj i) (hf.proj i))
  comp_deg hg hf := Gr.deg_pi_iff.mpr fun i => (C i).comp_deg (hg.proj i) (hf.proj i)
  d_comp f hg := Gr.pi_ext fun i => (C i).d_comp (Gr.proj i f) (hg.proj i)
  id_comp f := Gr.pi_ext fun i => (C i).id_comp (Gr.proj i f)
  comp_id f := Gr.pi_ext fun i => (C i).comp_id (Gr.proj i f)
  assoc h g f := Gr.pi_ext fun i => (C i).assoc (Gr.proj i h) (Gr.proj i g) (Gr.proj i f)

def piProj (i : I) : Strict (pi C) (C i) where
  obj X := X i
  map := {
    val := Gr.proj i
    deg := fun h => h.proj i
    d := fun _ => rfl
  }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem piProj_obj (i) (X : (pi C).Obj) : (piProj C i).obj X = X i := rfl

variable {C} {X Y : (pi C).Obj}

theorem pi_ext {f g : (pi C).hom X Y}
    (h : ∀ i, (piProj C i).map f = (piProj C i).map g) : f = g :=
  Gr.pi_ext h

def piCycle (f : ∀ i, (C i).Z (X i) (Y i)) : (pi C).Z X Y :=
  ⟨Gr.piMk (fun i => (f i).1) 0 (fun i => (f i).2.1), Gr.deg_piMk ..,
    Gr.pi_ext fun i => (f i).2.2⟩

theorem pi_hom_ext {f g : X ⟶ Y}
    (h : ∀ i, (piProj C i).h.map f = (piProj C i).h.map g) : f = g := by
  obtain ⟨f,rfl⟩ := (pi C).π_surjective f
  obtain ⟨g,rfl⟩ := (pi C).π_surjective g
  simp only [Strict.h_map_π] at h
  choose t ht he using fun i => (C i).π_eq_iff.mp (h i)
  exact (pi C).π_eq_iff.mpr
    ⟨Gr.piMk t _ ht,Gr.deg_piMk ..,Gr.pi_ext he⟩

theorem pi_hom_exists (f : ∀ i, X i ⟶ Y i) :
    ∃ g : X ⟶ Y, ∀ i, (piProj C i).h.map g = f i := by
  choose z hz using fun i => (C i).π_surjective (f i)
  exact ⟨(pi C).π (piCycle z), hz⟩

def piHom (f : ∀ i, X i ⟶ Y i) : X ⟶ Y :=
  (pi_hom_exists f).choose

theorem proj_piHom (f : ∀ i, X i ⟶ Y i) (i) :
    (piProj C i).h.map (piHom f) = f i :=
  (pi_hom_exists f).choose_spec i

/-- Read an H⁰ map at a coordinate. Use this for rewrites where the pointwise
objects are written `X i` rather than `(piProj C i).h.obj X`. -/
def piEval (f : X ⟶ Y) (i) : X i ⟶ Y i := (piProj C i).h.map f

@[simp] theorem piEval_comp {Z : (pi C).Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    piEval (f ≫ g) i = piEval f i ≫ piEval g i :=
  (piProj C i).h.map_comp ..

@[simp] theorem piEval_id (X : (pi C).Obj) (i) : piEval (𝟙 X) i = 𝟙 (X i) :=
  (piProj C i).h.map_id X

@[simp] theorem piEval_piHom (f : ∀ i, X i ⟶ Y i) (i) :
    piEval (piHom f) i = f i :=
  proj_piHom ..

theorem piEval_ext {f g : X ⟶ Y} (h : ∀ i, piEval f i = piEval g i) : f = g :=
  pi_hom_ext h

def piIso (e : ∀ i, X i ≅ Y i) : X ≅ Y where
  hom := piHom fun i => (e i).hom
  inv := piHom fun i => (e i).inv
  hom_inv_id := piEval_ext fun i => by
    rw [piEval_comp,piEval_piHom,piEval_piHom,piEval_id]
    exact (e i).hom_inv_id
  inv_hom_id := piEval_ext fun i => by
    rw [piEval_comp,piEval_piHom,piEval_piHom,piEval_id]
    exact (e i).inv_hom_id

theorem isIso_pi {f : X ⟶ Y} :
    IsIso f ↔ ∀ i, IsIso ((piProj C i).h.map f) := by
  constructor
  · intro _ i; infer_instance
  intro h
  have : ∀ i, IsIso (piEval f i) := h
  let e : X ≅ Y := piIso fun i => asIso (piEval f i)
  have : e.hom = f := pi_hom_ext fun i => piEval_piHom (fun j => piEval f j) i
  rw [← this]
  infer_instance

end DGCat

namespace Strict

variable {C : I → DGCat.{u}} {D : DGCat.{v}}

def pi (f : ∀ i, Strict D (C i)) : Strict D (DGCat.pi C) where
  obj X i := (f i).obj X
  map := Chain.pi fun i => (f i).map
  map_id X := Gr.pi_ext fun i => (f i).map_id X
  map_comp _ _ := Gr.pi_ext fun i => (f i).map_comp _ _

@[simp] theorem proj_pi (f : ∀ i, Strict D (C i)) (i) :
    (DGCat.piProj C i).comp (pi f) = f i := rfl

theorem pi_ext {f g : Strict D (DGCat.pi C)}
    (h : ∀ i, (DGCat.piProj C i).comp f = (DGCat.piProj C i).comp g) : f = g := by
  have ho : f.obj = g.obj := by
    funext X
    exact funext fun i => congrArg (fun p => p.obj X) (h i)
  obtain ⟨v,m,_,_⟩ := f
  obtain ⟨w,n,_,_⟩ := g
  obtain rfl : v = w := ho
  congr
  funext X Y
  exact Chain.ext fun z => DGCat.pi_ext fun i => by
    have : ∀ (p q : Strict D (C i)), p = q → p.map z ≍ q.map z := by
      rintro _ _ rfl; rfl
    exact eq_of_heq (this _ _ (h i))

end Strict
end OAI.NumberTheory.Langlands.DG
