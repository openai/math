module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedBasic

/-!
# Biproducing wires

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

namespace Preadd
variable (P : Preadd O Hom)
variable {A B C D : O}

def pair (f : Hom C A) (g : Hom C B) : Hom C (P.plus A B) :=
  P.comp (P.inl A B) f + P.comp (P.inr A B) g

def copair (f : Hom A C) (g : Hom B C) : Hom (P.plus A B) C :=
  P.comp f (P.fst A B) + P.comp g (P.snd A B)

@[simp] theorem fst_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.fst A B) (P.pair f g) = f := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] theorem snd_pair (f : Hom C A) (g : Hom C B) :
    P.comp (P.snd A B) (P.pair f g) = g := by
  simp [pair, comp_add, ← comp_assoc]

@[simp] theorem copair_inl (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inl A B) = f := by
  simp [copair, add_comp, comp_assoc]

@[simp] theorem copair_inr (f : Hom A C) (g : Hom B C) :
    P.comp (P.copair f g) (P.inr A B) = g := by
  simp [copair, add_comp, comp_assoc]

theorem pair_comp (f : Hom C A) (g : Hom C B) (h : Hom D C) :
    P.comp (P.pair f g) h = P.pair (P.comp f h) (P.comp g h) := by
  simp [pair, add_comp, comp_assoc]

theorem comp_copair (h : Hom C D) (f : Hom A C) (g : Hom B C) :
    P.comp h (P.copair f g) = P.copair (P.comp h f) (P.comp h g) := by
  simp [copair, comp_add, comp_assoc]

theorem copair_pair (f : Hom A D) (g : Hom B D) (i : Hom C A) (j : Hom C B) :
    P.comp (P.copair f g) (P.pair i j) = P.comp f i + P.comp g j := by
  simp [copair, add_comp, comp_assoc]

@[simp] theorem pair_fst_snd (A B) :
    P.pair (P.fst A B) (P.snd A B) = P.id _ := P.biprod A B

@[simp] theorem copair_inl_inr (A B) :
    P.copair (P.inl A B) (P.inr A B) = P.id _ := P.biprod A B

@[simp] theorem pair_eta (f : Hom C (P.plus A B)) :
    P.pair (P.comp (P.fst A B) f) (P.comp (P.snd A B) f) = f := by
  rw [← pair_comp, pair_fst_snd, id_comp]

@[simp] theorem copair_eta (f : Hom (P.plus A B) C) :
    P.copair (P.comp f (P.inl A B)) (P.comp f (P.inr A B)) = f := by
  rw [← comp_copair, copair_inl_inr, comp_id]

theorem pair_ext {f g : Hom C (P.plus A B)}
    (h₁ : P.comp (P.fst A B) f = P.comp (P.fst A B) g)
    (h₂ : P.comp (P.snd A B) f = P.comp (P.snd A B) g) : f = g := by
  rw [← P.pair_eta f, h₁, h₂, pair_eta]

theorem copair_ext {f g : Hom (P.plus A B) C}
    (h₁ : P.comp f (P.inl A B) = P.comp g (P.inl A B))
    (h₂ : P.comp f (P.inr A B) = P.comp g (P.inr A B)) : f = g := by
  rw [← P.copair_eta f, h₁, h₂, copair_eta]

def plusMap (f : Hom A C) (g : Hom B D) : Hom (P.plus A B) (P.plus C D) :=
  P.pair (P.comp f (P.fst A B)) (P.comp g (P.snd A B))

@[simp] theorem fst_plusMap (f : Hom A C) (g : Hom B D) :
    P.comp (P.fst C D) (P.plusMap f g) = P.comp f (P.fst A B) := P.fst_pair ..

@[simp] theorem snd_plusMap (f : Hom A C) (g : Hom B D) :
    P.comp (P.snd C D) (P.plusMap f g) = P.comp g (P.snd A B) := P.snd_pair ..

@[simp] theorem plusMap_inl (f : Hom A C) (g : Hom B D) :
    P.comp (P.plusMap f g) (P.inl A B) = P.comp (P.inl C D) f := by
  simp [plusMap, pair, add_comp, comp_assoc]

@[simp] theorem plusMap_inr (f : Hom A C) (g : Hom B D) :
    P.comp (P.plusMap f g) (P.inr A B) = P.comp (P.inr C D) g := by
  simp [plusMap, pair, add_comp, comp_assoc]

@[simp] theorem plusMap_pair (f : Hom A C) (g : Hom B D)
    {X} (i : Hom X A) (j : Hom X B) :
    P.comp (P.plusMap f g) (P.pair i j) = P.pair (P.comp f i) (P.comp g j) := by
  simp [plusMap, pair_comp, comp_assoc]

@[simp] theorem copair_plusMap {X} (i : Hom C X) (j : Hom D X) (f : Hom A C) (g : Hom B D) :
    P.comp (P.copair i j) (P.plusMap f g) = P.copair (P.comp i f) (P.comp j g) := by
  simp [copair, add_comp, comp_assoc]

@[simp] theorem plusMap_id (A B) :
    P.plusMap (P.id A) (P.id B) = P.id _ := by simp [plusMap]

theorem plusMap_comp {E F} (i : Hom C E) (j : Hom D F) (f : Hom A C) (g : Hom B D) :
    P.plusMap (P.comp i f) (P.comp j g) = P.comp (P.plusMap i j) (P.plusMap f g) := by
  simp [plusMap, pair_comp, comp_assoc]

end Preadd

end OAI.NumberTheory.BSD.RADCOM.Builder
