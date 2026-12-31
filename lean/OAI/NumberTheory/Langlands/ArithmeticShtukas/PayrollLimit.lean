module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Amp

/-!
Matching and bounds at refunds.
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

abbrev Vista.soloPlan (v : Vista g K) (d : Donor K) (k : g.d.High → ℤ) :=
  v.cut d (g.d.highFold k)

structure Vista.Call (v : Vista g K) (d : Donor K) (k : g.d.High → ℤ) : Prop where
  fresh : v.Fresh d
  safe : v.Safe d (g.d.highFold k)
  nonneg : 0 ≤ k
  mono : Monotone k
  restores : g.Fixes (d.frobs k)

abbrev Vista.factor (v : Vista g K) (d : Donor K) (k : g.d.High → ℤ) :=
  g.amp (v.r - g.d.highLag d.p k)

abbrev Spark.rotated (b : Spark g) (d : Donor K) (k : g.d.High → ℤ) :=
  b.atTurn (g.d.highLag d.p k)

def Payroll.Limit (o : Payroll D R Ξ) (d : Donor K) (hd : d.p ∉ g.S₀) : Prop :=
  ∀ b : Spark g, b.Short →
  ∃ M : ℝ, ∀ (v : Vista g K) (c) (k), v.Call d k →
    (b.rotated d k).All (v.soloPlan d k).Fits →
    ∀ i, R.PaidAt v b.slot ((b.rotated d k).palette mainU) i →
    ∀ n : ℝ, 0 < n →
    (R.hub D b.face i).Funds (n • (orth b.face).base)
      (M / v.factor d k / n^(g.clock.totalDim / 2))
      (o.pay v c ((b.rotated d k).palette mainU) i d hd (Ξ.refund d hd k))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
