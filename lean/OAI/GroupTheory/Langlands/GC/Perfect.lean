module

public import OAI.GroupTheory.Langlands.GC.Pair
public import OAI.GroupTheory.Langlands.GC.GMod

/-!
# Pairings nondegenerate in either or both variables
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands.GC

section Biadd

variable {A B D T : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup D] [AddCommGroup T]

/-- Postcompose. -/
def post (f : D →+ T) (p : A →+ B →+ D) : A →+ B →+ T :=
  biadd (fun x y ↦ f (p x y))
    (fun _ _ _ ↦ by rw [map_add, AddMonoidHom.add_apply, map_add])
    (fun _ _ _ ↦ by rw [map_add, map_add])

@[simp] theorem post_apply (f : D →+ T) (p : A →+ B →+ D) (x y) :
    post f p x y = f (p x y) := rfl

/-- Points on left detected by right. -/
def SeparatesLeft (p : A →+ B →+ D) : Prop :=
  ∀ x, (∀ y, p x y = 0) → x = 0

/-- Points on right detected by left. -/
def SeparatesRight (p : A →+ B →+ D) : Prop :=
  ∀ y, (∀ x, p x y = 0) → y = 0

/-- Nondegenerate in both variables. -/
structure Nondegenerate (p : A →+ B →+ D) : Prop where
  left : SeparatesLeft p
  right : SeparatesRight p

variable {p : A →+ B →+ D}

theorem SeparatesLeft.flip (h : SeparatesLeft p) : SeparatesRight p.flip := h
theorem SeparatesRight.flip (h : SeparatesRight p) : SeparatesLeft p.flip := h
theorem Nondegenerate.flip (h : Nondegenerate p) : Nondegenerate p.flip := ⟨h.right,h.left⟩

theorem SeparatesLeft.injective (h : SeparatesLeft p) : Function.Injective p :=
  (injective_iff_map_eq_zero _).mpr fun x hx ↦ h x (fun _ ↦ by rw [hx]; rfl)

theorem SeparatesRight.injective (h : SeparatesRight p) : Function.Injective p.flip :=
  h.flip.injective

theorem Nondegenerate.post (h : Nondegenerate p) {f : D →+ T} (hf : Function.Injective f) :
    Nondegenerate (post f p) where
  left x hx := h.left x (fun y ↦ hf ((hx y).trans (map_zero _).symm))
  right y hy := h.right y (fun x ↦ hf ((hy x).trans (map_zero _).symm))

end Biadd

namespace GMod

variable {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]
  {A B D E : GMod G}

def Pair.flip (p : Pair A B D) : Pair B A D where
  mul := p.mul.flip
  cont := p.cont.comp (continuous_snd.prodMk continuous_fst)
  comm g y x := p.comm g x y

@[simp] theorem Pair.flip_mul (p : Pair A B D) (x y) :
    p.flip.mul x y = p.mul y x := rfl

def Pair.post (p : Pair A B D) (f : Hom D E) : Pair A B E where
  mul := GC.post f.f p.mul
  cont := f.cont.comp p.cont
  comm g x y := by rw [post_apply, post_apply, p.comm, f.comm]

@[simp] theorem Pair.post_mul (p : Pair A B D) (f : Hom D E) (x y) :
    (p.post f).mul x y = f.f (p.mul x y) := rfl

/-- A finite discrete p-primary G-module. -/
structure FiniteP (p : ℕ) (A : GMod G) : Prop where
  finite : Finite A
  discrete : DiscreteTopology A
  killed : ∃ n : ℕ, ∀ x : A, p ^ n • x = 0

theorem FiniteP.res {p : ℕ} (h : A.FiniteP p) (r : J →ₜ* G) :
    (A.res r).FiniteP p :=
  ⟨h.finite,h.discrete,h.killed⟩

end GMod

/-- Finiteness of cohomology through degree 2. -/
structure Cx.FiniteLow (C : Cx) : Prop where
  zero : Finite (C.H 0)
  one : Finite (C.H 1)
  two : Finite (C.H 2)

end OAI.GroupTheory.Langlands.GC
