module

public import OAI.NumberTheory.Langlands.ED.Physical.Ever
public import OAI.NumberTheory.Langlands.ED.Anomaly
import OAI.NumberTheory.Langlands.ED.AnomalyBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

structure Sunny (F : (d → ℂ) → (d → ℂ) → Label) : Prop where
  swap (x y) : F y x = star (F x y)
  add (x y z) : F (x+y) z = ⟨(F x z).z + (F y z).z,(F x z).w + (F y z).w⟩
  scale (c : ℂ) (x y) : F (c • x) y = ⟨c * (F x y).z,c * (F x y).w⟩
  pos (x y) : 0 ≤ (F x x).z.re + (F y y).z.re - 2 * (F x y).w.re

variable [AnomalyAPI] [R.Coherent] {A : Diagram d R.B}

omit [Division] [Division.Laws] [PencilExtension] [AnomalyAPI] in
private lemma spin {u v : ℝ} {z : ℂ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ‖z‖^2 ≤ u*v) :
    0 ≤ u + v - 2 * z.re := by
  have k : (2 * ‖z‖)^2 ≤ (u + v)^2 := by nlinarith [sq_nonneg (u-v)]
  linarith [Complex.re_le_norm z,le_of_sq_le_sq k (by linarith)]

theorem sunny (v : s.Valid) (a : s.Horizontal A) :
    Sunny (horiz s A) where
  swap x y := by
    change _ = Label.mk (conj (gram A x y)) _
    rw [a.conj_gram v]
    unfold horiz
    rw [a.homega_swap v y x]
  add x y z := by unfold horiz; rw [a.gram_add_left v, a.homega_add v]
  scale c x y := by unfold horiz; rw [a.gram_smul_left v, a.homega_smul v]
  pos x y := spin (a.gram_nonneg v x).1 (a.gram_nonneg v y).1 ((AnomalyAPI.tests v).hBound a x y)

end OAI.NumberTheory.Langlands.ED.Physical
