module

public import OAI.NumberTheory.Langlands.ED.Physical
public import OAI.NumberTheory.Langlands.ED.Stretch

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type}

open Polynomial
variable {P : MP (d ⊕ e)}

private def bound (P : MP (d ⊕ e)) (n : ℕ) : Prop :=
  ∀ W, (pathPoly (fun z => P (stretch tag z W))).natDegree ≤ n

private theorem scale_edge (h : Rect P) (x : d → ℂ) (y : e → ℂ) (W) (z : ℂ) :
    edge (leftRow x) (rightRow y) (fun W => P (stretch tag z W)) W =
    z * edge (leftRow x) (rightRow y) P (stretch tag z W) := by
  have e : stretch tag z (dir (rightRow y) (leftRow x)) =
      z • dir (rightRow y) (leftRow x) := by
    ext i j; cases i <;> cases j <;> simp [stretch_apply, dir_apply, tag]
    ring
  simp only [edge, Pi.neg_apply, Pi.add_apply]
  conv_lhs =>
    rw [dxy,dxy,map_add,map_add,stretch_tag_mixed,e,h.line,h.line]
  ring

private lemma edge_rect (h : Rect P) (x y) : Rect (edge x y P) :=
  by simpa only [edge, neg_one_smul] using ((h.deriv x y).add (h.deriv y x)).smul (-1)

private theorem decrease (h : Rect P) (x : d → ℂ) (y : e → ℂ) {n} (hp : bound P (n+1)) :
    bound (edge (leftRow x) (rightRow y) P) n := by
  intro W
  let p := pathPoly (fun z => edge (leftRow x) (rightRow y) P (stretch tag z W))
  have pp (z) : p.eval z = _ :=
    ((edge_rect h (leftRow x) (rightRow y)).poly.stretched tag W).path z
  let q := fun W => pathPoly (fun z => P (stretch tag z W))
  have qp (W z) : (q W).eval z = _ := (h.poly.stretched tag W).path z
  have k : X * p = - ((q (W + dir (leftRow x) (rightRow y)) - q W)
      + (q (W + dir (rightRow y) (leftRow x)) - q W)) := by
    apply Polynomial.funext
    intro z
    simp only [eval_mul,eval_neg,eval_sub,eval_add,eval_X,pp,qp,← scale_edge h]
    rfl
  change p.natDegree ≤ n
  by_cases p0 : p = 0
  · simp [p0]
  suffices (X*p).natDegree ≤ n+1 by
    rw [natDegree_mul X_ne_zero p0,natDegree_X] at this
    omega
  rw [k,natDegree_neg]
  exact (natDegree_add_le ..).trans (max_le
    ((natDegree_sub_le ..).trans (max_le (hp _) (hp _)))
    ((natDegree_sub_le ..).trans (max_le (hp _) (hp _))))

/-- Contraction polynomial after adjoining a single test,
evaluated at an arbitrary old width (tests width zero). -/
def shotAt (x y : d → ℂ) (P : MP (Bool ⊕ d)) (W : Matrix d d ℂ) : ℂ :=
  edge (leftRow (axis true)) (rightRow y)
    (edge (leftRow (axis false)) (rightRow x) P) (sumMat 0 W)

private theorem through (h : Rect P) (hp : bound P 0)
    (V : Matrix d d ℂ) (W : Matrix e e ℂ) :
    P (sumMat V W) = P (sumMat V 0) := by
  let p := pathPoly (fun z => P (stretch tag z (sumMat V W)))
  have pq (z) : p.eval z = _ := (h.poly.stretched tag (sumMat V W)).path z
  have hh : p.eval 1 = p.eval 0 := by
    rw [eq_C_of_natDegree_le_zero (show p.natDegree ≤ 0 from hp _)]
    simp
  rw [pq, stretch_one, pq, tag, stretch_sum, stretch_false, stretch_true] at hh
  simpa using hh

private theorem edge_zero (h : Rect P) (hp : Constant tag P)
    (x : d → ℂ) (y : e → ℂ) : edge (leftRow x) (rightRow y) P = 0 := by
  funext W
  have hp0 : (fun U => P (stretch tag 0 U)) = P := funext fun U => hp U 0
  have g := scale_edge h x y W 0
  rw [hp0,zero_mul] at g
  exact g

lemma shotAt_quadratic {P : MP (Bool ⊕ d)} (h : Rect P) (hp : Quadratic tag P)
    (x y : d → ℂ) (W) : shotAt x y P W = shot x y P := by
  have q := decrease h (axis false) x (n := 1) hp
  have q' := decrease (edge_rect h ..) (axis true) y q
  unfold shotAt shot
  rw [through (edge_rect (edge_rect h ..) ..) q',
     show sumMat (d := Bool) (e := d) 0 0 = 0 by ext i j; cases i <;> cases j <;> rfl]

lemma shotAt_constant {P : MP (Bool ⊕ d)} (h : Rect P) (hp : Constant tag P)
    (x y : d → ℂ) (W) : shotAt x y P W = 0 := by
  unfold shotAt
  rw [edge_zero h hp]
  simp [edge,dxy]


end OAI.NumberTheory.Langlands.ED.Physical
