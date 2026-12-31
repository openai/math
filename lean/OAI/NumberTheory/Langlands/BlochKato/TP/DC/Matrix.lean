module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End
public import Mathlib.Data.Matrix.Basic

/-!
# Matrix actions on columns of complex elements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace DC

variable {R : Type} [Ring R] {X Y Z : DC R} {I J K : Type}

section

variable [Fintype I]

/-- Matrix on columns of elements. -/
def matVec (m : Matrix J I (X ⟶d Y)) (v : I → X) : J → Y :=
  fun j ↦ ∑ i, (m j i).f (v i)

theorem matVec_apply (m : Matrix J I (X ⟶d Y)) (v : I → X) (j) :
    matVec m v j = ∑ i, (m j i).f (v i) := rfl

theorem matVec_congr {X' Y' : DC R}
    {m : Matrix J I (X ⟶d Y)} {n : Matrix J I (X' ⟶d Y')}
    (h : X ⟶d X') (g : Y ⟶d Y') (e : ∀ j i, (n j i).comp h = g.comp (m j i))
    {v : I → X} {w : I → X'} (f : ∀ i, w i = h.f (v i)) (j) :
    matVec n w j = g.f (matVec m v j) := by
  simp only [matVec_apply, f, map_sum, ← LinearMap.comp_apply, ← Hom.comp_f, e]

theorem map_matVec (g : Y ⟶d Z) (m : Matrix J I (X ⟶d Y)) (v : I → X) (j) :
    g.f (matVec m v j) = matVec (m.map (g.comp ·)) v j := by
  simp [matVec_apply]

theorem matVec_map (m : Matrix J I (Y ⟶d Z)) (g : X ⟶d Y) (v : I → X) :
    matVec m (fun i ↦ g.f (v i)) = matVec (m.map (·.comp g)) v := rfl

theorem matVec_matVec [Fintype J] (n : Matrix K J (Y ⟶d Z)) (m : Matrix J I (X ⟶d Y))
    (v : I → X) :
    matVec n (matVec m v) =
      matVec (.of fun k i ↦ ∑ j, (n k j).comp (m j i)) v := by
  funext k
  simp only [matVec_apply, map_sum, Matrix.of_apply, Hom.sum_f, LinearMap.sum_apply,
    Hom.comp_f, LinearMap.comp_apply]
  exact Finset.sum_comm

theorem mul_matVec [Fintype J] (n : Matrix K J (End X)) (m : Matrix J I (End X))
    (v : I → X) : matVec (n * m) v = matVec n (matVec m v) :=
  (matVec_matVec ..).symm

theorem one_matVec [DecidableEq I] (v : I → X) : matVec (1 : Matrix I I (End X)) v = v := by
  funext i
  rw [matVec_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h.symm]
  · simp

theorem zero_matVec (v : I → X) : matVec (0 : Matrix J I (X ⟶d Y)) v = 0 := by
  funext i; simp [matVec_apply]

theorem add_matVec (m n : Matrix J I (X ⟶d Y)) (v : I → X) :
    matVec (m+n) v = matVec m v + matVec n v := by
  funext i; simp [matVec_apply, Finset.sum_add_distrib]

theorem matVec_single [DecidableEq I] (m : Matrix J I (X ⟶d Y)) (i : I) (x : X) (j) :
    matVec m (Pi.single i x) j = (m j i).f x := by
  rw [matVec_apply, Finset.sum_eq_single i] <;> simp_all

def matHom (m : Matrix J I (X ⟶d Y)) : pi (fun _ : I ↦ X) ⟶d pi (fun _ : J ↦ Y) :=
  piLift fun j ↦ ∑ i, (m j i).comp (eval _ i)

theorem matHom_f (m : Matrix J I (X ⟶d Y)) (v : I → X) :
    (matHom m).f v = matVec m v := by
  funext i
  simp [matHom, matVec_apply, LinearMap.sum_apply]

theorem matHom_injective : Function.Injective (matHom (X := X) (Y := Y) (I := I) (J := J)) := by
  classical
  intro m n h
  refine Matrix.ext fun j i ↦ Hom.ext (LinearMap.ext fun x ↦ ?_)
  rw [← matVec_single, ← matHom_f, h, matHom_f, matVec_single]

theorem matVec_add (m : Matrix J I (X ⟶d Y)) (v w : I → X) :
    matVec m (v+w) = matVec m v + matVec m w := by
  simp only [← matHom_f, map_add]

theorem matVec_zero (m : Matrix J I (X ⟶d Y)) : matVec m 0 = 0 := by
  rw [← matHom_f, map_zero]

theorem matVec_smul (m : Matrix J I (X ⟶d Y)) (r : R) (v : I → X) :
    matVec m (r • v) = r • matVec m v := by
  simp only [← matHom_f, map_smul]

end

/-! ### Action matrices -/

variable [Fintype I] {A : Type*} [Ring A] (φ : A →+* End X)

theorem action_matVec (a : A) (m : Matrix J I A) (v : I → X) (j) :
    (φ a).f (matVec (m.map φ) v j) = matVec ((a • m).map φ) v j := by
  rw [map_matVec]
  congr 2
  apply Matrix.ext
  intro k i
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Hom.mul_eq]

theorem matVec_action (m : Matrix J I A) (a : A) (hc : ∀ j i, Commute (m j i) a)
    (v : I → X) :
    matVec (m.map φ) (fun i ↦ (φ a).f (v i)) = matVec ((a • m).map φ) v := by
  rw [matVec_map]
  congr 1
  apply Matrix.ext
  intro j i
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← hc j i, map_mul]
  rfl

theorem action_mul_matVec [Fintype J] (n : Matrix K J A) (m : Matrix J I A) (v : I → X) :
    matVec ((n * m).map φ) v = matVec (n.map φ) (matVec (m.map φ) v) := by
  rw [Matrix.map_mul, mul_matVec]

end DC
end OAI.NumberTheory.Langlands.BlochKato.TP
