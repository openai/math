module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# Binary product complexes
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

def prodData (X Y : DC R) : DCData (X.ob.prod Y.ob) where
  d := X.d.prodMap Y.d
  p i := (X.p i).prodMap (Y.p i)
  dd := by intro; simp
  pp := by intro i j x; simp only [LinearMap.prodMap_apply, pp]; split <;> rfl
  dp := by intros; simp [dp]

abbrev prod (X Y : DC R) : DC R := ⟨_, X.prodData Y⟩

@[simp] theorem prod_d (X Y : DC R) (z : X.prod Y) :
    (X.prod Y).d z = (X.d z.1, Y.d z.2) := rfl

@[simp] theorem prod_p (X Y : DC R) (i : ℤ) (z : X.prod Y) :
    (X.prod Y).p i z = (X.p i z.1, Y.p i z.2) := rfl

variable {X Y X' Y' Z : DC R}

def fst (X Y : DC R) : X.prod Y ⟶d X := ⟨.fst .., fun _ ↦ rfl, fun _ _ ↦ rfl⟩
def snd (X Y : DC R) : X.prod Y ⟶d Y := ⟨.snd .., fun _ ↦ rfl, fun _ _ ↦ rfl⟩

def Hom.prod (f : Z ⟶d X) (g : Z ⟶d Y) : Z ⟶d X.prod Y :=
  ⟨f.f.prod g.f, by simp, by simp⟩

def Hom.coprod (f : X ⟶d Z) (g : Y ⟶d Z) : X.prod Y ⟶d Z :=
  ⟨f.f.coprod g.f, by simp, by simp⟩

def Hom.prodMap (f : X ⟶d X') (g : Y ⟶d Y') : X.prod Y ⟶d X'.prod Y' :=
  ⟨f.f.prodMap g.f, by simp, by simp⟩

def inl (X Y : DC R) : X ⟶d X.prod Y := X.id.prod 0
def inr (X Y : DC R) : Y ⟶d X.prod Y := Hom.prod 0 Y.id

@[simp] theorem fst_f (X Y : DC R) (p : X.prod Y) : (X.fst Y).f p = p.1 := rfl
@[simp] theorem snd_f (X Y : DC R) (p : X.prod Y) : (X.snd Y).f p = p.2 := rfl

@[simp] theorem inl_f (X Y : DC R) (x : X) : (inl X Y).f x = (x, 0) := rfl
@[simp] theorem inr_f (X Y : DC R) (y : Y) : (inr X Y).f y = (0, y) := rfl

@[simp] theorem Hom.prod_f (f : Z ⟶d X) (g : Z ⟶d Y) (z : Z) :
    (f.prod g).f z = (f.f z, g.f z) := rfl

@[simp] theorem Hom.coprod_f (f : X ⟶d Z) (g : Y ⟶d Z) (p : X.prod Y) :
    (f.coprod g).f p = f.f p.1 + g.f p.2 := rfl

@[simp] theorem Hom.prodMap_f (f : X ⟶d X') (g : Y ⟶d Y') (p : X.prod Y) :
    (f.prodMap g).f p = (f.f p.1, g.f p.2) := rfl

def prodH (X Y : DC R) (i : ℤ) :
    (X.prod Y).H i ≃ₗ[R] X.H i × Y.H i where
  __ := ((fst X Y).H i).prod ((snd X Y).H i)
  invFun p := (inl X Y).H i p.1 + (inr X Y).H i p.2
  left_inv p := by
    change (inl X Y).H i ((fst X Y).H i p) + (inr X Y).H i ((snd X Y).H i p) = p
    obtain ⟨z, rfl⟩ := (X.prod Y).mkH_surjective i p
    rw [Hom.H_mkH, Hom.H_mkH, Hom.H_mkH, Hom.H_mkH, ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    change (z.1.1, (0 : Y)) + ((0 : X), z.1.2) = z.1
    ext <;> simp
  right_inv := by
    rintro ⟨x, y⟩
    let a := (inl X Y).H i x + (inr X Y).H i y
    change ((fst X Y).H i a, (snd X Y).H i a) = _
    have h₁ : (fst X Y).comp (inl X Y) = X.id := rfl
    have h₂ : (fst X Y).comp (inr X Y) = 0 := rfl
    have h₃ : (snd X Y).comp (inl X Y) = 0 := rfl
    have h₄ : (snd X Y).comp (inr X Y) = Y.id := rfl
    simp only [a, map_add, ← LinearMap.comp_apply, ← Hom.comp_H, h₁, h₂, h₃, h₄]; simp

theorem prodH_apply (X Y : DC R) (i : ℤ) (p : (X.prod Y).H i) :
    X.prodH Y i p = ((fst X Y).H i p, (snd X Y).H i p) := rfl

theorem prodH_symm (X Y : DC R) (i : ℤ) (p : X.H i × Y.H i) :
    (X.prodH Y i).symm p = (inl X Y).H i p.1 + (inr X Y).H i p.2 := rfl

theorem prodH_cls (X Y : DC R) (i : ℤ) {z : X.prod Y} (h : (X.prod Y).d z = 0) :
    X.prodH Y i ((X.prod Y).cls i z) = (X.cls i z.1, Y.cls i z.2) := by
  rw [prodH_apply, Hom.H_cls _ _ h, Hom.H_cls _ _ h]
  rfl

@[simp] theorem Hom.prod_H (f : Z ⟶d X) (g : Z ⟶d Y) (i : ℤ) (z : Z.H i) :
    prodH X Y i ((f.prod g).H i z) = (f.H i z, g.H i z) := by
  rw [prodH_apply]
  simp only [← LinearMap.comp_apply, ← comp_H]
  rfl

theorem Hom.coprod_H (f : X ⟶d Z) (g : Y ⟶d Z) (i : ℤ) (p : X.H i × Y.H i) :
    (f.coprod g).H i ((prodH X Y i).symm p) = f.H i p.1 + g.H i p.2 := by
  have h₁ : (f.coprod g).comp (inl X Y) = f := by ext; simp
  have h₂ : (f.coprod g).comp (inr X Y) = g := by ext; simp
  simp only [prodH_symm, map_add, ← LinearMap.comp_apply, ← comp_H, h₁, h₂]

theorem Hom.prodMap_H (f : X ⟶d X') (g : Y ⟶d Y') (i : ℤ) (p : (X.prod Y).H i) :
    prodH X' Y' i ((f.prodMap g).H i p) =
      (f.H i (prodH X Y i p).1, g.H i (prodH X Y i p).2) := by
  simp only [prodH_apply, ← LinearMap.comp_apply, ← comp_H]
  rfl

theorem van_prod {i : ℤ} (hx : X.Van i) (hy : Y.Van i) : (X.prod Y).Van i := by
  constructor
  intro p q
  exact (X.prodH Y i).injective (Prod.ext (hx.elim _ _) (hy.elim _ _))

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
