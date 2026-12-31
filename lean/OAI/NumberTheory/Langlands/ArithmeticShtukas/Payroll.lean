module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galaxy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Inc
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds

/-!
A book of state tariffs for regular vista campaigns with clearing donor, capped
at reference. Unary stations at main tempo.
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

structure Payroll (D : Depot L) (R : RGov g K L) (G : Galaxy g K) where
  pay (v : Vista g K) (c : Multiplier) (x : Palette g.clock mainU) (i : R.Pad mainU)
      (d : Donor K) (hd : d.p ∉ g.S₀) :
    (G.orbit d hd).V →ₗ[ℂ] ((R.hub D x.shape i).C.Obj → ℂ)

structure Gov.Salaried (R : RGov g K L) (p : AbsPlan g K) (n : ℕ)
    (x : Palette g.clock mainU) (i : R.Pad mainU) : Prop
    extends R.At (County.absolute p).district n x i where
  ok : p.OK
  tempo : i.tempo = mainTempo

abbrev Gov.PaidAt (R : RGov g K L) (v : Vista g K) (n : ℕ) :=
  R.Salaried v.plain n

namespace Payroll
variable {Ξ : Galaxy g K}

structure Fair (o : Payroll D R Ξ) : Prop where
  charge {v n x i} (e : R.PaidAt v n x i) (c d hd A) :
    IsCharge (C := (R.hub D x.shape i).C.triCat) (o.pay v c x i d hd A)
  inc {v n x y i j} (e : R.PaidAt v n x i) (f : R.PaidAt v n y j) (h : x ≤ y) (c d hd A) :
    (R.absInc D v.plain x y i j).pull (o.pay v c y j d hd A) = o.pay v c x i d hd A

def Horizontal (o : Payroll D R Ξ) : Prop :=
  ∀ {v n x i}, R.PaidAt v n x i → ∀ c d hd d' hd',
    o.pay v c x i d hd (Ξ.orbit d hd).z = o.pay v c x i d' hd' (Ξ.orbit d' hd').z

end Payroll

end OAI.NumberTheory.Langlands.ArithmeticShtukas
