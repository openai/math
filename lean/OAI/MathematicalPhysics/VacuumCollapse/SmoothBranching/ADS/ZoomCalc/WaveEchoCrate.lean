module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices at unit scale

`Crate A` says A has price zero and is invertible even in residue
(exact price zero on its determinant). Estimates for matrix operations
and perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open scoped Matrix

variable {R n : Type} [Prices R] {p : ℝ}

section

variable {m : Type} {A : Matrix m n R}

theorem Price.transp (h : Price p A) : Price p Aᵀ :=
  fun _ _ => h _ _

theorem High.transp (h : High p A) : High p Aᵀ :=
  let ⟨_, hq, h⟩ := h
  h.transp.high hq

end

section

variable [AddCommGroup R] [PriceGroup R] {a b : R}

theorem Price.via (h : Price p a) (d : Price p (b - a)) : Price p b := by
  simpa only [sub_add_cancel] using d.add h

theorem ExactPrice.via (h : ExactPrice p a) (d : High p (b - a)) :
    ExactPrice p b := by
  simpa only [sub_sub_cancel] using h.sub d.sub_symm

end

section

variable [Mul R] [PriceMul R] {a b : R}

theorem Price.mul_at_unit (ha : Price p a) (hb : Price 0 b) : Price p (a*b) := by
  simpa only [add_zero] using ha.mul hb

theorem Price.unit_mul (ha : Price 0 a) (hb : Price p b) : Price p (a*b) := by
  simpa only [zero_add] using ha.mul hb

end

section

variable [Ring R] [PriceGroup R] [PriceMul R] {a b c d : R}

theorem Price.mul_sub_pair (ha : Price 0 a) (hd : Price 0 d)
    (hf : Price p (a - b)) (hg : Price p (c - d)) : Price p (a*c - b*d) :=
  Price.sub_trans (by rw [← mul_sub]; exact ha.unit_mul hg)
    (g := by rw [← sub_mul]; exact hf.mul_at_unit hd) (b := a*d)

end

section

variable [CommRing R] [PriceGroup R] [PriceMul R] [PriceOne R]

omit [PriceGroup R] in
private theorem pr {ι : Type} {s : Finset ι} {a : ι → R}
    (ha : ∀ i, Price 0 (a i)) : Price 0 (∏ i ∈ s, a i) := by
  simpa only [Finset.sum_const_zero] using
    Price.prod (s := s) (P := fun _ => 0) (fun i _ => ha i)

private theorem prSub {ι : Type} {s : Finset ι} {a b : ι → R}
    (ha : ∀ i, Price 0 (a i)) (hb : ∀ i, Price 0 (b i))
    (hd : ∀ i, Price p (a i - b i)) :
    Price p ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, sub_self]; exact Price.zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (ha i).mul_sub_pair (pr hb) (hd i) ih

variable [Fintype n] [DecidableEq n] {A B : Matrix n n R}

theorem Price.det_unit (h : Price 0 A) : Price 0 A.det := by
  rw [Matrix.det_apply']
  exact Price.sum fun _ _ => (Price.intCast _).unit_mul (pr (fun _ => h _ _))

theorem Price.adj_unit (h : Price 0 A) : Price 0 A.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  apply Price.det_unit
  intro k l
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact Price.one
  · exact Price.zero
  · exact h k l

theorem Price.det_sub_unit (h : Price 0 A) (g : Price 0 B)
    (d : Price p (A-B)) : Price p (A.det - B.det) := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply Price.sum
  intro i _
  rw [← mul_sub]
  exact (Price.intCast _).unit_mul
    (prSub (fun _ => h _ _) (fun _ => g _ _) (fun _ => d _ _))

/-- High difference of determinants; only one matrix needed at unit price. -/
theorem Price.det_via (h : Price 0 A) (d : High 0 (B-A)) :
    High 0 (B.det - A.det) := by
  have g := h.via d.price
  obtain ⟨_, hq, hd⟩ := d
  exact (g.det_sub_unit h hd).high hq

end

section

variable [Field R] [Fintype n] [DecidableEq n] {A B : Matrix n n R}

/-- Square matrix of price zero with determinant of exact price zero. -/
structure Crate (A : Matrix n n R) : Prop where
  price : Price 0 A
  det : ExactPrice 0 A.det

namespace Crate

theorem transpose (h : Crate A) : Crate Aᵀ :=
  ⟨h.price.transp, by rw [Matrix.det_transpose]; exact h.det⟩

variable [PriceGroup R]

theorem ne (h : Crate A) : A.det ≠ 0 := h.det.ne_zero

theorem unit (h : Crate A) : IsUnit A.det := isUnit_iff_ne_zero.mpr h.ne

theorem inv_mul (h : Crate A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul _ h.unit

theorem mul_inv (h : Crate A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ h.unit

variable [PriceMul R] [PriceOne R]

theorem one : Crate (1 : Matrix n n R) :=
  ⟨Price.one, by rw [Matrix.det_one]; exact ExactPrice.one⟩

theorem via (h : Crate A) (d : High 0 (B-A)) : Crate B :=
  ⟨h.price.via d.price, h.det.via (h.price.det_via d)⟩

variable [PriceInv R]

omit [PriceOne R] in
theorem mul (h : Crate A) (g : Crate B) : Crate (A*B) := by
  refine ⟨h.price.unit_mul g.price, ?_⟩
  simpa only [Matrix.det_mul, add_zero] using h.det.mul g.det

theorem inv (h : Crate A) : Crate A⁻¹ := by
  have hd := h.det.inv
  rw [neg_zero] at hd
  constructor
  · rw [Matrix.inv_def, Ring.inverse_eq_inv]
    simpa only [add_zero] using hd.price.smul h.price.adj_unit
  · rwa [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]

theorem inv_sub (h : Crate A) (g : Crate B) (d : Price p (A-B)) :
    Price p (A⁻¹ - B⁻¹) := by
  have H := (h.inv.price.unit_mul d.sub_symm).mul_at_unit g.inv.price
  rwa [mul_sub, h.inv_mul, sub_mul, mul_assoc, g.mul_inv, mul_one, one_mul] at H

theorem inv_via (h : Crate A) (d : High 0 (B-A)) : High 0 (B⁻¹ - A⁻¹) := by
  have g := h.via d
  obtain ⟨_, hq, hd⟩ := d
  exact (g.inv_sub h hd).high hq

end Crate

end

section

variable [Zoom] {a b : K}

theorem Low.pos_via (h : Low p a) (ha : 0 < a) (d : High p (b-a)) : 0 < b := by
  have g := (abs_lt.mp (d.abs_lt h)).1
  rwa [abs_of_pos ha, lt_sub_iff_add_lt, neg_add_cancel] at g

theorem Low.neg_via (h : Low p a) (ha : a < 0) (d : High p (b-a)) : b < 0 := by
  have g := (abs_lt.mp (d.abs_lt h)).2
  rwa [abs_of_neg ha, sub_lt_iff_lt_add, neg_add_cancel] at g

variable [Fintype n] [DecidableEq n] {A B : Matrix n n K}

theorem Crate.neg_via (h : Crate A) (ha : A.det < 0) (d : High 0 (B-A)) : B.det < 0 :=
  h.det.low.neg_via ha (h.price.det_via d)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
