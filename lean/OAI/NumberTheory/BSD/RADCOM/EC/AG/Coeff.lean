module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine

/-! # Coefficient readback on affine spectra -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

namespace Spec

variable [Algebra A B]

@[simp] lemma coeff_coord (A : Type) [CommRing A] [Algebra A B] (b : B) :
    coeff (coord A B b) = b :=
  Function.leftInverse_invFun (coord_injective A B) b

lemma coord_coeff {f : (Spec A B).Fn} (hf : f ∈ (Spec A B).Reg) :
    coord A B (coeff f) = f := by
  obtain ⟨b,rfl⟩ := exists_coord hf
  rw [coeff_coord]

lemma eval_coeff {f : (Spec A B).Fn} (hf : f ∈ (Spec A B).Reg)
    {S} (x : Spec A B S) : x (coeff f) = f x :=
  congrArg (Fn.eval x) (coord_coeff hf)

variable {m n : Type}

@[simp] lemma map_coord_coeff (A : Type) [CommRing A] [Algebra A B] (M : Matrix m n B) :
    (M.map (coord A B)).map coeff = M :=
  Matrix.ext fun _ _ => coeff_coord A _

lemma map_coeff_coord (M : Matrix m n (Spec A B).Fn) (h : ∀ i j, M i j ∈ (Spec A B).Reg) :
    (M.map coeff).map (coord A B) = M :=
  Matrix.ext fun i j => coord_coeff (h i j)

lemma eval_map_coeff (M : Matrix m n (Spec A B).Fn) (h : ∀ i j, M i j ∈ (Spec A B).Reg)
    {S} (x : Spec A B S) : (M.map coeff).map x = M.map (Fn.eval x) :=
  Matrix.ext fun i j => eval_coeff (h i j) x

lemma isUnit_coord_iff (A : Type) [CommRing A] [Algebra A B] (b : B) :
    IsUnit (coord A B b) ↔ IsUnit b := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have hi := Line.inv_mem (u := h.unit) (Line.mem_zero.mpr (coord_mem A b))
  rw [neg_zero, Line.mem_zero] at hi
  obtain ⟨c,hc⟩ := exists_coord hi
  have e : b * c = 1 := coord_injective A B (by
    rw [map_mul, hc, map_one]
    exact Units.mul_inv h.unit)
  exact ⟨⟨b,c,e,(mul_comm _ _).trans e⟩,rfl⟩

lemma isUnit_map_coord_iff [Fintype m] [DecidableEq m]
    (A : Type) [CommRing A] [Algebra A B] (M : Matrix m m B) :
    IsUnit (M.map (coord A B)) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det M]
  exact (show IsUnit ((coord A B).mapMatrix M).det ↔ _ by
    rw [← AlgHom.map_det, isUnit_coord_iff])

end Spec

end OAI.NumberTheory.BSD.RADCOM.AG
