module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute

/-!
# Chamber readings in cap units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

structure CapPrint (D : Depot L) (R : RGov g K L) (Ξ : Galaxy g K) where
  stamp (v : Vista g K) (d : Donor K) (hd : d.p ∉ g.S₀) (f : Fold g.d.Leg)
      (c : Multiplier) (x : Palette g.clock mainU) (i : R.Pad mainU) :
    (Ξ.orbit d hd).V →ₗ[ℂ] ((R.hub D x.shape i).C.Obj → ℂ)

namespace CapPrint

variable {Ξ : Galaxy g K}

structure Firm (t : CapPrint D R Ξ) : Prop where
  charge {p : AbsPlan g K} {d f n x i}
      (mem : Visit.one d f ∈ p.visits) (e : R.Salaried p n x i) (hd c z) :
    IsCharge (C := (R.hub D x.shape i).C.triCat) (t.stamp p.vista d hd f c x i z)
  inc {p : AbsPlan g K} {d f n x y i j}
      (mem : Visit.one d f ∈ p.visits) (e : R.Salaried p n x i) (e' : R.Salaried p n y j)
      (le : x ≤ y) (hd c z) :
    (R.absInc D p x y i j).pull (t.stamp p.vista d hd f c y j z) =
      t.stamp p.vista d hd f c x i z
  rotate {v : Vista g K} {d} {l r : Fold g.d.Leg} {n x i}
      (rot : l.Rotate r) (left : R.Salaried (v.cut d l) n x i)
      (right : R.Salaried (v.cut d r) n x i) (hd c z) :
    t.stamp v d hd l c x i z = t.stamp v d hd r c x i z
  /-- Comparing through a wafer at a common wall station suffices. -/
  wall {v : Vista g K} {d} {l r : Fold g.d.Leg} {n x y w i j k}
      (edge : l.Wall r)
      (left : R.Salaried (v.cut d l) n x i) (right : R.Salaried (v.cut d r) n y j)
      (wl : R.Salaried (v.wall d l r) n x i) (wr : R.Salaried (v.wall d l r) n y j)
      (top : R.Salaried (v.wall d l r) n w k)
      (xw : x ≤ w) (yw : y ≤ w) (hd c z) :
    ∃ Y, IsCharge (C := (R.hub D w.shape k).C.triCat) Y ∧
      (R.absInc D (v.wall d l r) x w i k).pull Y = t.stamp v d hd l c x i z ∧
      (R.absInc D (v.wall d l r) y w j k).pull Y = t.stamp v d hd r c y j z

end CapPrint
end OAI.NumberTheory.Langlands.ArithmeticShtukas
