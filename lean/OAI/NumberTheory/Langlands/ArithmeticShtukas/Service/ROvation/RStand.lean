module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Guide
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SpotLit.SpotLag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Berth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Toll

/-!
# Regular stand after lag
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

namespace Service

variable {d : Donor K} {Q : Service g.setup L d.p} {a : Q.film.Tariff D}
variable {x : Ramp g.clock I} {A : Face}

variable {r : Q.RHitch R}
variable {b : U.Branch V} {v : LongVisit g K I} {c : County g K I} {δ : g.d.Leg → ℝ}

namespace ROvation

lemma stand (p : Q.ROvation d r) (θ : Q.scope.theta = g.frob d.F) (l : Q.LagLodge a)
    {w : J → ℝ} (hv : c.LitBerth U x v δ) (vd : v.d = d)
    (spot : SpotLit U A x) (hw : b.Far w) :
    a.Stand p.guide R.buttons Q.dials g.dimensions (R.rPatch c x) A x.shape b
      (fun _ => ()) (Q.landing v x ∘ b.base) w
      (slotScale (g.clock.vol δ)) where
  ne := spot.nonempty
  finale := by
    obtain ⟨_, t, u⟩ := hv.arrives θ vd b
    exact p.finale u t hw
  ready := p.ready hw
  uniform := by
    subst d
    exact l.uniform ((spot.lamp hv.color hv.nonneg).pull b.tendsto)
      (hw.lim.eventually (eventually_ge_atTop 1))

end ROvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
