module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Arithmetic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

universe u v w
variable {r : ThermalInput} {q s t : GrowthTerm}
variable {R : Type u} {I : Type v} {J : Type w}

instance [Finite I] [Finite J] [HeightBound R] : HeightBound (Matrix I J R) :=
  .map (fun A i j => A i j)

instance [Monoid R] [HeightBound R] : HeightBound Rˣ := .map (fun u => (u.val,u.inv))

namespace WithinBound
variable [HeightBound R]

section
variable [Finite I] [Finite J]

theorem mat {A : Matrix I J R} (h : ∀ i j, WithinBound r (A i j) t) : WithinBound r A t := h

theorem entry {A : Matrix I J R} (h : WithinBound r A t) (i j) : WithinBound r (A i j) t := h i j

end

section
variable [Monoid R] {u : Rˣ}

theorem unit (hv : WithinBound r u.val s) (hi : WithinBound r u.inv t) :
    WithinBound r u (s.join t) := ⟨hv.of_left,hi.of_right⟩

theorem val (h : WithinBound r u t) : WithinBound r u.val t := h.1

theorem unitInv (h : WithinBound r u t) : WithinBound r u⁻¹ t := ⟨h.2,h.1⟩

end

section
variable [Semiring R] [BoundedArithmetic R]

def dotBill (R : Type u) [Semiring R] [HeightBound R] [BoundedArithmetic R]
    (q s t : GrowthTerm) : GrowthTerm :=
  (sumPaid.{u,v} (X := R) (q := q)
    (s := (BoundedArithmetic.mul (X := R)).bill.chain (s.join t))).bill

theorem dot [Fintype I] {x y : I → R}
    (hc : WithinBound r (Fintype.card I) q) (hx : WithinBound r x s) (hy : WithinBound r y t) :
    WithinBound r (x ⬝ᵥ y) (dotBill.{u,v} R q s t) :=
  sumAll hc (fun i => (hx.ap i).mul (hy.ap i))

theorem mulVec [Finite J] [Fintype I] {A : Matrix J I R} {x : I → R}
    (hc : WithinBound r (Fintype.card I) q) (ha : WithinBound r A s) (hx : WithinBound r x t) :
    WithinBound r (A.mulVec x) (dotBill.{u,v} R q s t) :=
  pi (fun j => dot hc (pi (ha.entry j)) hx)

theorem matMul {K : Type*} [Finite J] [Finite K] [Fintype I]
    {A : Matrix J I R} {B : Matrix I K R}
    (hc : WithinBound r (Fintype.card I) q) (ha : WithinBound r A s) (hb : WithinBound r B t) :
    WithinBound r (A * B) (dotBill.{u,v} R q s t) :=
  mat (fun j k => dot hc (pi (ha.entry j)) (pi (hb.entry · k)))

end

variable [CommRing R] [BoundedArithmetic R]

theorem detPaid : BoundExists fun t =>
    ∀ {r} {I : Type v} [DecidableEq I] [Fintype I] {A : Matrix I I R},
    WithinBound r (Fintype.card I) q → WithinBound r A s → WithinBound r A.det t := by
  start_ticket
  intro r I _ _ A hc ha
  rw [Matrix.det_apply']
  apply sumAll
  · rw [Fintype.card_perm]
    exact (hc.pow hc).smaller (Nat.factorial_le_pow _)
  intro σ
  apply WithinBound.mul
  · apply WithinBound.castInt
    apply WithinBound.split (Equiv.Perm.sign σ = 1)
    · intro h
      rw [h]
      exact .fixed
    · intro h
      rw [(Int.units_eq_one_or _).resolve_left h]
      exact .fixed
  · exact prodAll hc (fun i => ha.entry _ _)

theorem det [DecidableEq I] [Fintype I] {A : Matrix I I R}
    (hc : WithinBound r (Fintype.card I) q) (ha : WithinBound r A s) :
    WithinBound r A.det (detPaid.{u,v} (R := R) (q := q) (s := s)).bill :=
  detPaid.pay hc ha

theorem adjugatePaid : BoundExists fun t =>
    ∀ {r} {I : Type v} [DecidableEq I] [Fintype I] {A : Matrix I I R},
    WithinBound r (Fintype.card I) q → WithinBound r A s → WithinBound r A.adjugate t := by
  start_ticket
  intro r I _ _ A hc ha
  apply mat
  intro i j
  rw [Matrix.adjugate_apply]
  apply det hc
  apply mat
  intro a b
  rw [Matrix.updateRow_apply, Pi.single_apply]
  exact WithinBound.ite _ (.ite _ .fixed .fixed) (ha.entry _ _)

theorem adjugate [DecidableEq I] [Fintype I] {A : Matrix I I R}
    (hc : WithinBound r (Fintype.card I) q) (ha : WithinBound r A s) :
    WithinBound r A.adjugate (adjugatePaid.{u,v} (R := R) (q := q) (s := s)).bill :=
  adjugatePaid.pay hc ha
