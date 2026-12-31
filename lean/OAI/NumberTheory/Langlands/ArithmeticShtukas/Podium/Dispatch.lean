module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room.Perch

/-!
# Authority at a satellite

All trolleys canonically bootstrapped at a given station's grant,
with witnesses and realization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open Mountain Clearance
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type}

abbrev Room.Allowance (a : Room K r) (M : Type) :=
  Grant M a.raw a.U a.recd

abbrev Panel.strait (x y : Panel) (d : ℕ) (c : TariffCard) (τ : Mountain.Task M) :=
  (x.thermo y d c).strait τ.a

variable [GeneralizedBooleanAlgebra M]

def Room.Dispatch (a : Room K r) (x y : Panel) (d : ℕ) (c : TariffCard) (τ : Mountain.Task M)
    (g : a.Allowance M) : Prop :=
  ∀ l, (x.thermo y d c).Satellite (a.perch x.F y.F) τ l →
    let t := (x.thermo y d c).trolley (a.perch x.F y.F) g τ l
    Nonempty (t.Voucher t.hull) ∧ t.Realizes t.rack

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
