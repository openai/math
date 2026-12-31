module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Basic

/-!
# Grading for the Cartan wave system

We represent Lie algebra elements (skew for the tractor metric) with
two raised indices, saving only strict upper triangle entries. This
diagonalizes the dilations.

More precisely, when zooming in by writing z = d x at one of the ends:

* we apply the tractor gauge `boost d`;
* we multiply the parallel vacuum tractor by d⁻¹;
* by the coordinate change the connection coefficients take an extra factor
  d; after gauge transformation also, they thus change by `boostA d`;
* strictly upper triangular connection slots then transform by powers
  of d given by `pairGrade`.

Expressing the connection against our reference coframe (which is
unchanged in the new units), its coefficients transform by `scaleW`
accordingly. Grade 0 corresponds to the translation part (determines
the coframe), grade 2 the opposite.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cartan
open scoped Matrix

def boost (d : ℝ) : Mat 6 6 :=
  Matrix.diagonal (tx d⁻¹ (tx d 1))

def boostAdj (d : ℝ) (m : Mat 6 6) : Mat 6 6 :=
  boost d * m * boost d⁻¹

def boostI (d : ℝ) (v : V 6) : V 6 :=
  d⁻¹ • (boost d *ᵥ v)

def boostA (d : ℝ) (a : Fiber) : Fiber :=
  fun i => d • boostAdj d (a i)

abbrev PairIdx := {p : Fin 6 × Fin 6 // p.1 < p.2}

def pairGrade (i : PairIdx) : Fin 3 :=
  if i.val.1 = 0 then (if i.val.2 = 1 then 1 else 0)
  else if i.val.1 = 1 then 2
  else 1

abbrev Slot := Fin 4 × PairIdx

def grade (i : Slot) : Fin 3 := pairGrade i.2

abbrev HVal := PairIdx → ℝ
abbrev WVal := Slot → ℝ

def upper (m : Mat 6 6) : HVal :=
  fun i => (m * tau) i.val.1 i.val.2

def bivector (h : HVal) : Mat 6 6 :=
  Matrix.of fun i j =>
    if hij : i < j then h ⟨(i, j), hij⟩
    else if hji : j < i then -h ⟨(j, i), hji⟩
    else 0

def lower (h : HVal) : Mat 6 6 :=
  bivector h * tau

/-- Coefficients in reference coframe b. -/
def encode (b : Mat 4 4) (a : Fiber) : WVal :=
  fun s => ∑ j, b⁻¹ j s.1 * upper (a j) s.2

def wRow (w : WVal) (i : Fin 4) : HVal := fun p => w (i, p)

/-- Reconstructing a Lie algebra valued one-form. -/
def decode (b : Mat 4 4) (w : WVal) : Fiber :=
  fun j => ∑ i, b i j • lower (wRow w i)

def scaleW (d : ℝ) (w : WVal) : WVal :=
  fun i => d ^ (grade i).val * w i

def scaleH (d : ℝ) (h : HVal) : HVal :=
  fun i => d ^ ((pairGrade i).val + 1) * h i

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
