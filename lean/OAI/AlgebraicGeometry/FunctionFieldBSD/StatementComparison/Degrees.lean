module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Degree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts


@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
open OAI.ArithmeticGeometry.FunctionField

variable (B : Base)

local instance : AlgebraicGeometry.IsNoetherian B.X := ⟨⟩

private lemma dim : Order.krullDim B.X ≤ 1 := (curve B).dim.le

private def primes : (curve B).Place ≃ B.X.PrimeDiv where
  toFun v := ⟨v.x,(places B v).coheight⟩
  invFun x := ⟨x.1, by
    change IsClosed ({x.1} : Set B.X)
    refine closure_subset_iff_isClosed.mp fun y h => ?_
    have l : y ≤ x.val := specializes_iff_mem_closure.mpr h
    exact (Specializes.antisymm (x.isMin (dim B) l) l).eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {B}

open Scheme

local notation "o" => genericPoint B.X

local notation "K" => B.X.functionField

variable (l : OAI.ArithmeticGeometry.FunctionField.Line B.X)

private def unit (i : B.X) : Kˣ := ev o ((framing l).u i)

private lemma ord_eq (a : Kˣ) (v : (curve B).Place) :
    Curve.orderAt (B := curve B) l a v =
    (framed l).divisor (a * unit l o : Kˣ) (primes B v) := by
  let x : B.X := v.x
  have hx : o ∈ l.U x :=
    (genericPoint_specializes x).mem_open (l.U x).isOpen (l.mem _)
  let g : Kˣ := germU (l.g x o) o ⟨hx,l.mem _⟩
  change ord ((a : K) * g.val) x = ord ((a.val * (unit l o).val) / (framed l).weight x) x
  have hg : g * unit l x = unit l o :=
    (eq_div_iff_mul_eq').mp ((framing l).eqn x o o hx (l.mem _))
  let t := ev x ((framing l).u x)
  have h : (unit l x : K) = toFrac x t * (framed l).weight x :=
    ((framing l).reg x (l.mem _)).genericValue_eq
  rw [← hg, Units.val_mul, h, ← mul_assoc, ← mul_assoc,
    mul_div_cancel_right₀ _ ((framed l).weight_ne_zero x),
    ord_mul (mul_ne_zero a.ne_zero g.ne_zero) ((t.isUnit.map (toFrac x)).ne_zero),
    ord_toFrac_of_unit t.isUnit, add_zero]

private lemma log_q (v : (curve B).Place) :
    Real.log v.q =
      (B.π.pointDegree v.x : ℝ) * (B.deg * Real.log B.p) := by
  let := B.π.pointAlgebra v.x
  have : Finite (B.X.residueField v.x) := Curve.Good.finite v
  have h : v.q = B.q ^ B.π.pointDegree v.x :=
    Module.natCard_eq_pow_finrank («K» := B.k) (V := B.X.residueField v.x)
  rw [h, B.q_eq, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]

lemma support (a : Kˣ) :
    {v : (curve B).Place | Curve.orderAt (B := curve B) l a v ≠ 0}.Finite := by
  simp only [ord_eq, ← Finsupp.mem_support_iff]
  exact (Finset.finite_toSet _).preimage (primes B).injective.injOn

lemma log_normalization (a : Kˣ) :
    Real.log B.p * (B.absDeg (picard.cl l) : ℝ) =
    ∑ᶠ v : (curve B).Place, Real.log v.q * (Curve.orderAt (B := curve B) l a v : ℝ) := by
  simp only [log_q, ord_eq]
  let D := (framed l).divisor (a * unit l o : Kˣ)
  let f (x : B.X.PrimeDiv) :=
    (B.π.pointDegree x : ℝ) * (B.deg * Real.log B.p) * (D x : ℝ)
  change Real.log B.p * ((B.deg * (B.X.pic (framed l)).degree B.π : ℤ) : ℝ) =
    ∑ᶠ v, f (primes B v)
  rw [finsum_comp_equiv, finsum_eq_sum_of_support_subset _ (s := D.support)]
  · have e := (framed l).degree_eq_sum B.π (dim B)
      B.π.isRegularLocalRing (a * unit l o).ne_zero
    rw [Pic.degree_pic, e]
    unfold Finsupp.sum
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by dsimp [f,D]; ring)
  · intro x hx
    by_contra h
    have : D x = 0 := Finsupp.notMem_support_iff.mp h
    exact hx (show f x = 0 by simp [f,this])

def degrees (B : Base) : (curve B).Degrees picard where
  degree L := Real.log B.p * (B.absDeg L : ℝ)
  support l a := support (B := B) l a
  log_normalization l a := log_normalization (B := B) l a

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison
