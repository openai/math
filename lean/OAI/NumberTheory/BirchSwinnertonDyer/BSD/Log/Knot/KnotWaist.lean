module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.KnotVector

/-!
# A knot for the right unitor

Treats also units after arbitrary base changes, to avoid transport.
The knot `waist X U` defined for any `U` is a simple relabeling
whenever the latter is rank one (singleton shape, identity projector).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory

variable {R : Type*} [Ring R]

namespace Knot
open Proj

/-- The unitor shape condition, for use in formulas that undergo base change. -/
structure Simple (U : Raw R) : Prop where
  unique : Nonempty (Unique U.shape)
  one i j : U.proj i j = 1

variable {R' : Type*} [Ring R'] (φ : R →+* R')

theorem simple_unit : Simple (standard R 1) :=
  ⟨⟨(inferInstance : Unique Unit)⟩,fun _ _ => rfl⟩

theorem Simple.push {U} (h : Simple U) :
    Simple ((Raw.baseChange φ).obj U) :=
  ⟨h.unique, fun i j => show φ (U.proj i j) = 1 from by rw [h.one, map_one]⟩

theorem Simple.over {U : Raw R} (h : Simple U) (S : Subring R) :
    U.over S :=
  fun i j => by rw [h.one]; exact S.one_mem

def waist (X U : Raw R) : Knot X U X where
  hom := Raw.hom (Matrix.of fun i j => X.proj i j.1) (Matrix.mul_one _)
    (Matrix.ext (fun i j => congrArg (· i j.1) X.proj_idem))
  inv := Raw.hom (Matrix.of fun i j => X.proj i.1 j)
    (Matrix.ext (fun i j => congrArg (· i.1 j) X.proj_idem)) (Matrix.one_mul _)

variable {X Y U : Raw R}

theorem waist_hom_matrix (i j) :
    (waist X U).hom.matrix i j = X.proj i j.1 := rfl

theorem waist_inv_matrix (i j) :
    (waist X U).inv.matrix i j = X.proj i.1 j := rfl

theorem over_waist {S : Subring R} (h : X.over S) : (waist X U).Over S :=
  ⟨fun _ _ => h .., fun _ _ => h ..⟩

theorem push_waist :
    (waist X U).push φ = waist ((Raw.baseChange φ).obj X) ((Raw.baseChange φ).obj U) := rfl

namespace Simple

variable (h : Simple U)
include h

theorem tight (X : Raw R) : (waist X U).Tight where
  inv_hom := Hom.ext_matrix <| Matrix.ext fun i j => by
    let := h.unique.some
    change ∑ k : X.shape × U.shape, X.proj i k.1 * X.proj k.1 j = X.proj i j
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    exact congrArg (· i j) X.proj_idem
  hom_inv := Hom.ext_matrix <| Matrix.ext fun i j => by
    change (X.proj * X.proj) i.1 j.1 = X.proj i.1 j.1 * U.proj i.2 j.2
    rw [h.one,mul_one,X.proj_idem]

def label (X : Raw R) : (waist X U).Label where
  tight := h.tight X
  e := letI := h.unique.some; Equiv.prodUnique X.shape U.shape
  hom _ _ := rfl
  inv _ _ := rfl

@[reassoc]
theorem hom_naturality (f : X ⟶ Y) :
    (waist X U).hom ≫ f = grid f (𝟙 U) ≫ (waist Y U).hom := by
  apply Hom.ext_matrix
  refine Matrix.ext fun i j => ?_
  let := h.unique.some
  change (f.matrix * X.proj) i j.1 = ∑ k : Y.shape × U.shape,
    Y.proj i k.1 * (f.matrix k.1 j.1 * U.proj k.2 j.2)
  rw [Fintype.sum_prod_type, Hom.right_matrix]
  simp only [Fintype.sum_unique, h.one, mul_one]
  exact congrArg (· i j.1) f.left_matrix.symm

@[reassoc]
theorem inv_naturality (f : X ⟶ Y) :
    f ≫ (waist Y U).inv = (waist X U).inv ≫ grid f (𝟙 U) := by
  apply Hom.ext_matrix
  refine Matrix.ext fun i j => ?_
  let := h.unique.some
  change (Y.proj * f.matrix) i.1 j = ∑ k : X.shape × U.shape,
    f.matrix i.1 k.1 * U.proj i.2 k.2 * X.proj k.1 j
  rw [Fintype.sum_prod_type, Hom.left_matrix]
  simp only [Fintype.sum_unique, h.one, mul_one]
  exact congrArg (· i.1 j) f.right_matrix.symm

theorem waist_map (f : X ⟶ Y) :
    (waist X U).map (waist Y U) f (𝟙 U) = f := by
  rw [map, ← h.hom_naturality, (h.tight X).inv_hom_assoc]

end Simple
end Knot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
