module

public import OAI.NumberTheory.Langlands.ED.Diagram.PostIso.Post
public import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Price

/-!
# Pricing after post-composition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open Set
variable {R' : Arith}
variable [PencilExtension.{0}] {s : Scalar R} {s' : Scalar R'}
variable {F : AF R.B R'.B} {A : Diagram d R.B} {B : Diagram d R'.B}

namespace PostIso.Match

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {n : B.EMeter T} {E : Set S} {U : Set T}
variable {i : PostIso F A B}
variable (k : i.Match m n E U) (ha : s.Family univ A) (hb : s'.Family univ B)
variable (pm : A.Paints m) (pn : B.Paints n)
    (hE : MeasurableSet E) (hU : MeasurableSet U)
variable {r : ℝ} (hr : ∀ X, brank (F X) = r * brank X)
include k hb pm pn hE hU hr

theorem law (pos : 0 < brank (B 0)) :
    n.law.real U = m.law.real E := by
  apply mul_right_cancel₀ pos.ne'
  rw [← measure_eq, ← pn.slice_base hU,
    ← brank_iso ((k.slice hb.determined pn hU).iso 0), hr, pm.slice_base hE, measure_eq,
    ← brank_iso (i.iso 0), hr]
  ring

variable [R.Coherent] [R'.Coherent]
include ha

theorem price {a b : ℝ}
    (hd : ∀ X, bdeg (F X) = a * bdeg X + b * brank X) (x y) :
    B.price n x y U = (a / r) • A.price m x y E := by
  have v := k.slice hb.determined pn hU
  have eq V : (slice_family hb n U).degreeForm V =
      a * (slice_family ha m E).degreeForm V := by
    induction V using mat_induction with
    | mat W =>
      rw [Scalar.Family.degreeForm_mat, Scalar.Family.degreeForm_mat,
        ← bdeg_iso (v.iso W), ← bdeg_iso (v.iso 0), hd, hd,
        (slice_family ha m E).brank_apply W]
      push_cast
      ring
    | add X Y h k => rw [map_add, map_add, h, k, mul_add]
    | smul c X h => rw [map_smul, map_smul, h, smul_eq_mul, smul_eq_mul]; ring
  rw [Complex.real_smul, pn.price_eq hb hU, pm.price_eq ha hE, eq, ← brank_iso (i.iso 0),
    hr, Complex.ofReal_mul, Complex.ofReal_div, div_mul_div_comm]

end PostIso.Match
end OAI.NumberTheory.Langlands.ED.Diagram
