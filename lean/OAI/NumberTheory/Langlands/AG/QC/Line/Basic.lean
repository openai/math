module

public import OAI.NumberTheory.Langlands.AG.Bund

/-!
# Lines on a space

A `QC.Line` is a vector bundle of rank one. Its underlying object of
`QC X` is `L.sheaf`. Compare `Bund`; `QC.Line` does not have a category
instance; for morphisms use `L.sheaf ⟶ L'.sheaf`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}

namespace QC

/-- A line (vector bundle of rank one). -/
structure Line (X : Space k) where
  /-- Underlying quasi-coherent module. -/
  sheaf : QC X
  isLine : sheaf.IsLine

namespace Line

/-- As a vector bundle. -/
abbrev bund (L : Line X) : Bund X := ⟨L.sheaf, L.isLine.isBundle⟩

/-- Pull back a line. -/
def pull (L : Line Y) (f : X ⟶ Y) : Line X :=
  ⟨(QC.pull f).obj L.sheaf, L.isLine.pull f⟩

@[simp]
theorem pull_sheaf (L : Line Y) (f : X ⟶ Y) :
    (L.pull f).sheaf = (QC.pull f).obj L.sheaf := rfl

theorem pull_comp (L : Line Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.pull (f ≫ g) = (L.pull g).pull f := rfl

@[simp]
theorem pull_id (L : Line X) : L.pull (𝟙 _) = L := rfl

/-- A frame at a point, recorded by the coefficient functional. -/
structure Frame (L : Line X) {A} (x : X A) where
  /-- Coefficients with respect to this frame. -/
  coeffL : L.sheaf.obj x ≃ₗ[A] A

namespace Frame

variable {L : Line X} {A : CommAlgCat.{0} k} {x : X A}

/-- Coefficient function. Unbundled, for ease of simplification. -/
def coeff (e : L.Frame x) (m : L.sheaf.obj x) : A := e.coeffL m

@[simp↓] lemma coeffL_apply (e : L.Frame x) (m : L.sheaf.obj x) :
    e.coeffL m = e.coeff m := rfl

section

variable (e : L.Frame x) (m n : L.sheaf.obj x) (a : A)

lemma coeff_injective : Function.Injective e.coeff := e.coeffL.injective

@[simp] lemma coeff_zero : e.coeff 0 = 0 := e.coeffL.map_zero
@[simp] lemma coeff_add : e.coeff (m + n) = e.coeff m + e.coeff n := map_add e.coeffL _ _
@[simp] lemma coeff_neg : e.coeff (-m) = -e.coeff m := map_neg e.coeffL _
@[simp] lemma coeff_sub : e.coeff (m - n) = e.coeff m - e.coeff n := map_sub e.coeffL _ _
@[simp] lemma coeff_smul : e.coeff (a • m) = a * e.coeff m := e.coeffL.map_smul _ _

end

/-- The generating vector. -/
def vec (e : L.Frame x) : L.sheaf.obj x := e.coeffL.symm 1

@[simp]
theorem coeff_vec (e : L.Frame x) : e.coeff e.vec = 1 :=
  e.coeffL.apply_symm_apply _

@[simp]
theorem coeff_smul_vec (e : L.Frame x) (m : L.sheaf.obj x) :
    (e.coeff m) • e.vec = m := e.coeff_injective (by simp)

@[ext]
theorem ext (e e' : L.Frame x) (h : e.vec = e'.vec) : e = e' := by
  have : e.coeffL = e'.coeffL := by
    ext m
    have hm := e.coeff_smul_vec m
    rw [h] at hm
    simpa using congrArg e'.coeff hm
  cases e; cases e'
  cases this
  rfl

end Frame
end Line
end QC

end OAI.NumberTheory.Langlands.AG
