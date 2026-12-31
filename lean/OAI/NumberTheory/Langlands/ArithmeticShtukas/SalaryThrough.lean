module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Drive.DriverPay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.Kiosk

/-!
# Horizontal pulling at salary appointments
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

variable {x y : Palette g.clock mainU} {n : ℕ} {i j : R.Pad mainU} {q : Fuel}
variable {p p' : AbsPlan g K} {v : Vista g K}

namespace Gov.Drive

variable [Theme.GrowLaw] (h : R.Drive D q)
include h

lemma kiosk {Z : Type*} [AddCommGroup Z]
    (Y : ∀ (x : Palette g.clock mainU) (i : R.Pad mainU), (R.hub D x.shape i).C.Obj → Z)
    (charge : ∀ {x i}, R.Salaried p n x i → IsCharge (C := (R.hub D x.shape i).C.triCat) (Y x i))
    (edge : ∀ {x y i j}, R.Salaried p n x i → R.Salaried p n y j → x ≤ y →
      (R.absInc D p x y i j).pull (Y y j) = Y x i)
    (hi : R.Salaried p n x i) (hj : R.Salaried p n y j) :
    (R.absThrough D p n x y i j).pull (Y y j) = Y x i :=
  (h.central hi.ok).kiosk Y (fun a => charge (a.salaried hi.ok))
    (fun a b => edge (a.salaried hi.ok) (b.salaried hi.ok)) hi.here hj.here

end Gov.Drive

namespace Payroll.Fair

variable [Theme.GrowLaw] {Ξ : Galaxy g K} {o : Payroll D R Ξ}
    (f : o.Fair) (h : R.Drive D q)
include f h

lemma through_plain (hi : R.PaidAt v n x i) (hj : R.PaidAt v n y j) (c d hd A) :
    (R.absThrough D v.plain n x y i j).pull (o.pay v c y j d hd A) = o.pay v c x i d hd A :=
  h.kiosk (fun x i => o.pay v c x i d hd A)
    (fun a => f.charge a ..) (fun a b l => f.inc a b l ..) hi hj

lemma through (hi : R.Salaried p n x i) (hj : R.Salaried p n y j) (c d hd A) :
    (R.absThrough D p n x y i j).pull (o.pay p.vista c y j d hd A) = o.pay p.vista c x i d hd A := by
  rw [h.through_plain hi hj]
  exact f.through_plain h (h.plain hi) (h.plain hj) c d hd A

end Payroll.Fair
end OAI.NumberTheory.Langlands.ArithmeticShtukas
