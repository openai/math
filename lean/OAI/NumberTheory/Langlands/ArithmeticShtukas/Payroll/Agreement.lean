module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PayrollLimit

/-!
Overlap criterion at main-tempo unary stations (through payroll).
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

variable {Ξ : Galaxy g K}

/--
Some station on each zero-return campaign where refund salaries of
the chosen and clearing donors agree on the generator.

This can be checked via lag claims through each zero appointment.
-/
def Payroll.Coincides (o : Payroll D R Ξ) : Prop :=
  ∀ (v : Vista g K) (d : Donor K) (h : v.Fresh d) (n : ℕ) (c),
  ∃ x i, R.Salaried (v.soloPlan d 0) n x i ∧
    o.pay v c x i d h.good (Ξ.orbit d h.good).z =
      o.pay v c x i v.clear h.vista.good (Ξ.orbit v.clear h.vista.good).z

/-- The surrogate donors (where the vista will not test their own claims). -/
def Payroll.Filled (o : Payroll D R Ξ) : Prop :=
  ∀ {v n x i} (e : R.PaidAt v n x i) (c d hd), d.p = v.clear.p →
    o.pay v c x i d hd (Ξ.orbit d hd).z =
      o.pay v c x i v.clear e.ok.vista.good (Ξ.orbit v.clear e.ok.vista.good).z

end OAI.NumberTheory.Langlands.ArithmeticShtukas
