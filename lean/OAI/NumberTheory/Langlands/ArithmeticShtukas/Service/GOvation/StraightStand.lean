module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GOvation.GStand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.StraightLag
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Stipend
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Straight-lag provisioning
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

variable {M : Type} {Z : UFrame M} {c : V.Branch Z} {w : M → ℝ}

lemma straight_stand (he : (Excursion.straight g s I d).Eligible S U x)
    (hk : Lags.Fresh b k) (spot : SpotLit U A x) (hw : c.Far w) :
    a.Stand p.guide G.buttons Q.dials g.dimensions (G.gPatch x) A x.shape (b.trans c)
      (fun j => d.frobs (k (c.base j)))
      (g.lagSites Q.scope k (x.reindex b.base) ∘ c.base) w (fun _ => 1) := by
  have st := p.stand l (he.straight_lag hk) rfl (z := 1) tendsto_const_nhds spot hw
  rw [Excursion.straight_drive, Config.lag_one, ClockData.vol_zero,
    show slotScale 1 = fun _ => 1 from funext slotScale_one] at st
  exact st

lemma stipend (hd : d.p ∉ S) : Q.Stipend d p.guide a := by
  intro I J M U V Z t i b k n w hp hi hk hw
  have st := p.straight_stand l (hp.straight U s hd) hk
    (.full (t.stars U) t.slots) hw
  exact ⟨_, st.slip hi⟩

end GOvation
end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
