module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Horn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate.Resonates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChartDisplacement

/-!
# Evaluated displacement charges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Geometry.Langlands Probability.Langlands

open Arith _root_.MeasureTheory
open scoped Ac

variable {R : Arith} {v : R.Place}
variable [LMS.RevalueAPI.{0}] {A : Row R.B}

/-- Priced from x to y, so this is displacement y to x. -/
def breath (e : v.Eval) (x y : v.Lat A.bdl) : Measure ℝ :=
  displacement (e.pt y) (e.pt x)

lemma breath_boxed (e : v.Eval) {x y : v.Lat A.bdl} {M}
    (l : shift y (-M) ≤ x) (u : x ≤ shift y M) :
    Boxed (breath e x y) M := by
  have l' : shift (e.pt y) (-M) ≤ e.pt x := (e.pt_shift ..).symm.le.trans (e.pt_mono l)
  have u' : e.pt x ≤ shift (e.pt y) M := (e.pt_mono u).trans (e.pt_shift ..).le
  constructor
  · rw [isProbabilityMeasure_iff_real, breath, displacement_univ, e.system.mass]
  · exact (((le_ae_displacement ..).mpr l').and
      ((ae_displacement_le ..).mpr u')).mono fun _ h => abs_le.mpr h

@[simp] lemma breath_self (e : v.Eval) (x : v.Lat A.bdl) :
    breath e x x = Measure.dirac 0 := by
  rw [breath, displacement_self, e.system.mass]
  simp

lemma breath_crate [v.Central] [BFSingAPI v.Tors] (e : v.Eval)
    (c d : Crate v A.bdl) {i : Crate.In v A.bdl} {o : Crate.Out v A.bdl}
    (hi : c.Rings i) (ho : d.Hears o) :
    v.singLaw e (i.f ≫ₐ o.f) = ENNReal.ofReal A.dim • breath e c.x d.x := by
  rw [hi.eq, ho.eq]
  exact e.displacement_chart d.x c.x d.g c.g d.act c.act

omit [LMS.RevalueAPI] in
lemma Boxed.thermal_smul {μ : Measure ℝ} {M a J} (b : Boxed μ M) (ha : 0 < a) (hJ : 0 < J) :
    thermal (ENNReal.ofReal a • μ) J = ↑(J * Real.log (a * thermalZ μ J)) := by
  have e : thermalZ (ENNReal.ofReal a • μ) J = a * thermalZ μ J := by
    simp [thermalZ, integral_smul_measure, ENNReal.toReal_ofReal ha.le]
  rw [thermal, ite_eq_right hJ.ne', e, ite_eq_right (mul_pos ha (b.positive hJ)).ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
