module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Guide
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SpotLit.ExposureLamp

/-!
# Moving-lag billing campaign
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

namespace GOvation

variable {h : Q.GHitch K G s} (p : Q.GOvation d S h) (l : Q.LagLodge a)
variable {b : U.Branch V} {e : Excursion g K s I} {z : s.Packet → TimeGroup K}
    {k : J → s.Packet → ℤ} {y : Ramp g.clock J}
include p l

lemma stand {M : Type} {Z : UFrame M} {c : V.Branch Z} {w : M → ℝ}
    (he : e.Exposure S b k x y) (ed : e.d = d) (ht : Tendsto e.pre U.f (𝓝 z))
    (spot : SpotLit U A x) (hw : c.Far w) :
    a.Stand p.guide G.buttons Q.dials g.dimensions (G.gPatch x) A x.shape (b.trans c)
      (e.drives b k ∘ c.base) (g.lagSites Q.scope k y ∘ c.base) w
      (slotScale (g.clock.vol (g.lag s z))) where
  ne := spot.nonempty
  finale := p.finale he ed ht hw
  ready := p.ready he ed hw
  uniform := by
    subst d
    exact l.uniform ((spot.lamp_g he).pull c.tendsto) (hw.lim.eventually (eventually_ge_atTop 1))

end GOvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
