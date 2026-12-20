module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Seed
public import Mathlib.Algebra.Group.Hom.Instances

/-!
# Basic seeded algebra

Preadditive wire calculus and covariance.

-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]

namespace Preadd

variable (P : Preadd O Hom) {A B C : O}

attribute [simp] id_comp comp_id fst_inl fst_inr snd_inl snd_inr

def compL (h : Hom B C) : Hom A B →+ Hom A C :=
  AddMonoidHom.mk' _ (P.comp_add h)

def compR (h : Hom A B) : Hom B C →+ Hom A C :=
  AddMonoidHom.mk' (fun f => P.comp f h) (fun f g => P.add_comp f g h)

@[simp] theorem comp_zero (h : Hom B C) (A) :
    P.comp h (0 : Hom A B) = 0 := map_zero (P.compL h)

@[simp] theorem zero_comp (h : Hom A B) (C) :
    P.comp (0 : Hom B C) h = 0 := map_zero (P.compR h)

theorem comp_sub (h : Hom B C) (f g : Hom A B) :
    P.comp h (f - g) = P.comp h f - P.comp h g := map_sub (P.compL h) f g

theorem sub_comp (f g : Hom B C) (h : Hom A B) :
    P.comp (f - g) h = P.comp f h - P.comp g h := map_sub (P.compR h) f g

theorem comp_neg (h : Hom B C) (f : Hom A B) :
    P.comp h (-f) = -P.comp h f := map_neg (P.compL h) f

theorem neg_comp (f : Hom B C) (h : Hom A B) :
    P.comp (-f) h = -P.comp f h := map_neg (P.compR h) f

end Preadd

namespace Seed
variable {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B : O}

theorem galois (f : Hom A B) : GaloisConnection (s.map f) (s.comap f) := fun u v => s.gc f u v

theorem monotone_map (f : Hom A B) : Monotone (s.map f) := (s.galois f).monotone_l
theorem monotone_comap (f : Hom A B) : Monotone (s.comap f) := (s.galois f).monotone_u

@[simp] theorem map_bot (f : Hom A B) : s.map f ⊥ = ⊥ := (s.galois f).l_bot
@[simp] theorem comap_top (f : Hom A B) : s.comap f ⊤ = ⊤ := (s.galois f).u_top

theorem map_sup (f : Hom A B) (u v) : s.map f (u ⊔ v) = s.map f u ⊔ s.map f v :=
  (s.galois f).l_sup

@[simp] theorem map_neg (f : Hom A B) (u) : s.map (-f) u = s.map f u := by
  have a (g : Hom A B) : s.map (-g) u ≤ s.map g u := by
    simpa [s.map_zero] using s.map_sub 0 g u
  exact le_antisymm (a f) (by simpa using a (-f))

theorem map_add (f g : Hom A B) (u) : s.map (f + g) u ≤ s.map f u ⊔ s.map g u := by
  simpa using s.map_sub f (-g) u

attribute [simp] map_id map_zero

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
