module

public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A universal pair of commuting maps

Small wrapper to do product algebra universally (before acting).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open scoped TensorProduct

variable (A : Type*) [CommRing A]

def Double := A ⊗[ℤ] A

namespace Double

@[no_expose] instance : CommRing (Double A) := inferInstanceAs (CommRing (A ⊗[ℤ] A))

variable {A}

def left : A →+* Double A :=
  (Algebra.TensorProduct.includeLeft (S := ℤ)).toRingHom

def right : A →+* Double A :=
  Algebra.TensorProduct.includeRight.toRingHom

variable {B : Type*} [Ring B] (f g : A →+* B) (h : ∀ a b, Commute (f a) (g b))

def pair : Double A →+* B :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom h).toRingHom

@[simp] lemma pair_left (a : A) : pair f g h (left a) = f a :=
  DFunLike.congr_fun
    (Algebra.TensorProduct.lift_comp_includeLeft f.toIntAlgHom g.toIntAlgHom h) _

@[simp] lemma pair_right (a : A) : pair f g h (right a) = g a :=
  DFunLike.congr_fun
    (Algebra.TensorProduct.lift_comp_includeRight' f.toIntAlgHom g.toIntAlgHom h) _

private lemma pure (a b : A) : left a * right b = (a ⊗ₜ[ℤ] b : Double A) := by
  suffices (a ⊗ₜ[ℤ] 1) * (1 ⊗ₜ[ℤ] b) = a ⊗ₜ[ℤ] b from this
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

@[elab_as_elim] lemma induction {motive : Double A → Prop} (x : Double A)
    (left : ∀ a, motive (left a)) (right : ∀ a, motive (right a))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (mul : ∀ a b, motive a → motive b → motive (a*b)) : motive x :=
  TensorProduct.inductionOn (motive := motive) x
    (fun a b => by rw [← pure]; exact mul _ _ (left _) (right _)) add

end Double
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
