module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Fibers and augmentations
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace DC

variable {R : Type} [Ring R]

namespace Hom

variable {X Y Z X' Y' : DC R}

/-- Homotopy fiber, convention: cone shifted down. Differential
`(x,y) ↦ (dx, -(f x + dy))`. -/
abbrev fiber (f : X ⟶d Y) : DC R := f.cone.shift (-1)

theorem fiber_d (f : X ⟶d Y) (z : f.fiber) :
    f.fiber.d z = (X.d z.1, -(f.f z.1 + Y.d z.2)) := by ext <;> simp [fiber]

theorem fiber_p (f : X ⟶d Y) (i : ℤ) (z : f.fiber) :
    f.fiber.p i z = (X.p i z.1, Y.p (i-1) z.2) := by simp [fiber, sub_eq_add_neg]

theorem fiber_van (f : X ⟶d Y) (i : ℤ) : f.fiber.Van i ↔ f.cone.Van (i-1) :=
  shift_van _ _ _

def fiberProj (f : X ⟶d Y) : f.fiber ⟶d X :=
  ⟨.fst _ _ _, by intro z; rw [fiber_d]; rfl, by intro i z; rw [fiber_p]; rfl⟩

def fiberIn (f : X ⟶d Y) : Y.shift (-1) ⟶d f.fiber := f.coneIn.shift (-1)

@[simp] theorem fiberProj_f (f : X ⟶d Y) (z) : f.fiberProj.f z = z.1 := rfl

@[simp] theorem fiberIn_f (f : X ⟶d Y) (y) : f.fiberIn.f y = (0, y) := rfl

def fiberMap (f : X ⟶d Y) (f' : X' ⟶d Y') (u : X ⟶d X') (v : Y ⟶d Y')
    (h : ∀ x, f'.f (u.f x) = v.f (f.f x)) : f.fiber ⟶d f'.fiber :=
  (f.coneMap f' u v h).shift (-1)

@[simp] theorem fiberMap_f (f : X ⟶d Y) (f' : X' ⟶d Y') (u v h) (z) :
    (f.fiberMap f' u v h).f z = (u.f z.1, v.f z.2) := rfl

/-- Map in along a kernel. -/
def intoFiber (g : Y ⟶d Z) (f : X ⟶d Y) (h : ∀ x, g.f (f.f x) = 0) :
    X ⟶d g.fiber where
  f := f.f.prod 0
  d_f x := by rw [fiber_d]; simp [h]
  p_f i x := by rw [fiber_p]; simp

@[simp] theorem intoFiber_f (g : Y ⟶d Z) (f : X ⟶d Y) (h) (x) :
    (g.intoFiber f h).f x = (f.f x, 0) := rfl

/-- Map out to a cokernel. -/
def fromCone (f : X ⟶d Y) (g : Y ⟶d Z) (h : ∀ x, g.f (f.f x) = 0) :
    f.cone ⟶d Z :=
  ⟨g.f.comp (.snd ..), by simp [h], by simp⟩

@[simp] theorem fromCone_f (f : X ⟶d Y) (g : Y ⟶d Z) (h) (z) :
    (f.fromCone g h).f z = g.f z.2 := rfl

/-- Augmentation equivalence for kernel. -/
theorem intoFiber_quasi (g : Y ⟶d Z) (f : X ⟶d Y) (s : SES f.f g.f) :
    (g.intoFiber f s.zero).Quasi := by
  have k : Short (g.intoFiber f s.zero) (g.fiberMap Z.id g Z.id (fun _ ↦ rfl)) := by
    apply Short.ofSES
    constructor
    · exact fun _ _ e ↦ s.inj (congrArg Prod.fst e)
    · intro w
      constructor
      · intro e
        obtain ⟨x, hx⟩ := (s.ex w.1).mp (congrArg Prod.fst e)
        exact ⟨x, Prod.ext hx (congrArg Prod.snd e).symm⟩
      · rintro ⟨x, rfl⟩
        exact Prod.ext (s.zero _) rfl
    · intro w
      obtain ⟨y, hy⟩ := s.surj w.1
      exact ⟨(y, w.2), Prod.ext hy rfl⟩
  exact k.quasi_first.mpr fun i ↦
    (fiber_van _ i).mpr (Z.id.quasi_iff.mp (quasi_id Z) _)

/-- Augmentation equivalence for cokernel. -/
theorem fromCone_quasi (f : X ⟶d Y) (g : Y ⟶d Z) (s : SES f.f g.f) :
    (f.fromCone g s.zero).Quasi := by
  have k : Short (X.id.coneMap f X.id f (fun _ ↦ rfl)) (f.fromCone g s.zero) := by
    apply Short.ofSES
    constructor
    · intro _ _ e
      have a := congrArg Prod.fst e
      exact Prod.ext a (s.inj (congrArg Prod.snd e))
    · intro w
      constructor
      · intro e
        obtain ⟨x, hx⟩ := (s.ex w.2).mp e
        exact ⟨(w.1, x), Prod.ext rfl hx⟩
      · rintro ⟨x, rfl⟩
        exact s.zero _
    · intro z
      obtain ⟨y, hy⟩ := s.surj z
      exact ⟨(0, y), hy⟩
  exact k.quasi_second.mpr (X.id.quasi_iff.mp (quasi_id X))

end Hom

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
