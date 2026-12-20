module

public import OAI.NumberTheory.BSD.C11.D.Display.Defs

/-!
# Changing the object or indices of a display
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11.D.Display

variable {C C' : Stage} {V : C.Obj} {V' : C'.Obj} {P S P' S' : Type}

/-- Push forward along a ring homomorphism, e.g., transport, cylindrical
extension, or action on endomorphisms of a functor. -/
def push (g : Display V P S) (k : C'.Scalars Kalg)
    (f : V.End →+* V'.End)
    (h : ∀ c, f (g.scal.map V c) = k.map V' c) :
    Display V' P S where
  scal := k
  ρ := f.comp g.ρ
  constant c := by rw [RingHom.comp_apply, g.constant, h]
  shift b := f (g.shift b)
  shift_zero := by rw [g.shift_zero, map_one]
  shift_add _ _ := by rw [g.shift_add, map_mul]
  shift_mul _ _ := by rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, g.shift_mul, map_mul]

/-- Reindex axes and relabel sectors. -/
def reshape (g : Display V P S) (e : P ≃ P') (s : S → S') :
    Display V P' S' where
  scal := g.scal
  ρ := g.ρ.comp (RingHom.pi fun a => Pi.evalRingHom _ (s a.1, a.2 ∘ e.symm))
  constant := g.constant
  shift b := g.shift (b ∘ e)
  shift_zero := g.shift_zero
  shift_add _ _ := g.shift_add _ _
  shift_mul b f := by
    change g.shift _ * g.ρ (fun a => f (s a.1, a.2 ∘ e.symm)) =
      g.ρ (fun a => f (s a.1, a.2 ∘ e.symm + b)) * _
    rw [g.shift_mul]
    have ha (p : P → Tors) : (p + b ∘ e) ∘ e.symm = p ∘ e.symm + b := by
      funext; simp
    simp_rw [ha]

/-- Reassociate a word-of-words as words of larger grid shape. -/
def flatten {I J : Type} (g : Display V ((I × J) × P) (I × J → S)) :
    Display V (I × (J × P)) (I → J → S) :=
  g.reshape (Equiv.prodAssoc ..) Function.curry

end OAI.NumberTheory.BSD.C11.D.Display
