module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Straight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Start
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charge

/-!
# Maker's published triple

Construction of the determinant triple at a maker singleton,
by reading on a fixed arithmetic ray of separated lags for one donor
(intended: split). As with `Maker` itself, requires qualifications
on all service inputs including the tariff used.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Maker

open _root_.CategoryTheory SatakeEq DG

variable (t : Maker G)

variable (D) (η : (g.d.High → TimeGroup K) → (t.C D ⟶ t.C D))

/-- From a salary at the spark station. -/
def triple (Y : (t.B D).Obj → ℂ) : Triple (ZF K g.ι) g.n where
  D := (t.C D).triCat
  move X z := (η (g.start z)).h.obj X
  y := (t.enter D).pull Y

/-- The published edition.
Lag index n, packet j ↦ (j+1)*n turns. Drawn width with fixed multiplier. -/
def edition (d : Donor K) (Q : Service g.setup L d.p)
    (h : Q.GHitch K G (Stage.last g.N_pos)) (a : Q.film.Tariff D) (c : Multiplier) :
    Triple (ZF K g.ι) g.n :=
  t.triple D η (Q.straight d h a (fun _ => c) t.p t.i (.left mainU (fun _ => UFrame.omega))
    (fun n j => ((j.val + 1) * n.2 : ℕ)))

end Maker
end OAI.NumberTheory.Langlands.ArithmeticShtukas
