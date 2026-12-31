module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DCBasic

/-!
# Diagrams of complexes
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open DC

/-- A diagram of complexes. -/
structure Film (R D : Type) [Ring R] [Preorder D] where
  X : D → DC R
  arr : ∀ {i j}, i ≤ j → (X i ⟶d X j)
  arr_self (i) (x) : (arr (le_refl i)).f x = x
  arr_arr {i j k} (a : i ≤ j) (b : j ≤ k) (x) :
    (arr b).f ((arr a).f x) = (arr (a.trans b)).f x

namespace Film

attribute [simp] arr_self arr_arr

variable {R D E : Type} [Ring R] [Preorder D] [Preorder E]

structure Hom (F G : Film R D) where
  app : ∀ i, F.X i ⟶d G.X i
  naturality {i j} (a : i ≤ j) (x) :
    (G.arr a).f ((app i).f x) = (app j).f ((F.arr a).f x)

scoped infixr:25 " ⟶f " => Hom

variable {F G H J : Film R D}

theorem Hom.ext {f g : F ⟶f G} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f; cases g
  cases funext h; rfl

@[ext] theorem Hom.ext_apply {f g : F ⟶f G} (h : ∀ i x, (f.app i).f x = (g.app i).f x) :
    f = g :=
  Hom.ext fun i ↦ DC.Hom.ext_apply (h i)

def id (F : Film R D) : F ⟶f F where
  app i := (F.X i).id
  naturality _ _ := rfl

@[simp] theorem id_app (F : Film R D) (i) : F.id.app i = (F.X i).id := rfl

def Hom.comp (g : G ⟶f H) (f : F ⟶f G) : F ⟶f H where
  app i := (g.app i).comp (f.app i)
  naturality a x := by simp [naturality]

@[simp] theorem Hom.comp_app (g : G ⟶f H) (f : F ⟶f G) (i) :
    (g.comp f).app i = (g.app i).comp (f.app i) := rfl

@[simp] theorem Hom.id_comp (f : F ⟶f G) : G.id.comp f = f := rfl
@[simp] theorem Hom.comp_id (f : F ⟶f G) : f.comp F.id = f := rfl

theorem Hom.comp_assoc (h : H ⟶f J) (g : G ⟶f H) (f : F ⟶f G) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (F ⟶f G) := ⟨⟨fun _ ↦ 0, by simp⟩⟩

@[simp] theorem Hom.zero_app (i) : (0 : F ⟶f G).app i = 0 := rfl

theorem Hom.naturality_comp (f : F ⟶f G) {i j} (a : i ≤ j) :
    (G.arr a).comp (f.app i) = (f.app j).comp (F.arr a) :=
  DC.Hom.ext_apply (f.naturality a)

theorem Hom.naturality_H (f : F ⟶f G) {i j} (a : i ≤ j) (n) (x) :
    (G.arr a).H n ((f.app i).H n x) = (f.app j).H n ((F.arr a).H n x) := by
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, f.naturality_comp]
  simp

theorem arr_self_eq (F : Film R D) (i) : F.arr (le_refl i) = (F.X i).id :=
  DC.Hom.ext_apply (F.arr_self i)

theorem arr_arr_comp (F : Film R D) {i j k} (a : i ≤ j) (b : j ≤ k) :
    (F.arr b).comp (F.arr a) = F.arr (a.trans b) :=
  DC.Hom.ext_apply (F.arr_arr a b)

@[simp] theorem arr_self_H (F : Film R D) (i) (n) (x) :
    (F.arr (le_refl i)).H n x = x := by rw [arr_self_eq]; simp

@[simp] theorem arr_arr_H (F : Film R D) {i j k} (a : i ≤ j) (b : j ≤ k) (n) (x) :
    (F.arr b).H n ((F.arr a).H n x) = (F.arr (a.trans b)).H n x := by
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, arr_arr_comp]

/-- Reindex. -/
abbrev pre (F : Film R D) (g : E → D) (hg : Monotone g) : Film R E where
  X i := F.X (g i)
  arr a := F.arr (hg a)
  arr_self i x := F.arr_self (g i) x
  arr_arr a b x := F.arr_arr (hg a) (hg b) x

theorem pre_X (F : Film R D) (g : E → D) (hg : Monotone g) (i) :
    (F.pre g (@hg)).X i = F.X (g i) := rfl

theorem pre_arr (F : Film R D) (g : E → D) (hg : Monotone g) {i j} (a : i ≤ j) :
    (F.pre g (@hg)).arr a = F.arr (hg a) := rfl

def Hom.pre (f : F ⟶f G) (g : E → D) (hg : Monotone g) :
    F.pre g (@hg) ⟶f G.pre g (@hg) where
  app i := f.app (g i)
  naturality a x := f.naturality (hg a) x

theorem Hom.pre_app (f : F ⟶f G) (g : E → D) (hg : Monotone g) (i) :
    (f.pre g (@hg)).app i = f.app (g i) := rfl

end Film
end OAI.NumberTheory.Langlands.BlochKato.TP
