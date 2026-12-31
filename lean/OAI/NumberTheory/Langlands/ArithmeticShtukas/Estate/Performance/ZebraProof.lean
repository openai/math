module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Zebra
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Album.AlbumPlay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Billing.BillPickup
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Billing.BillRead
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Performance.PerfResilient
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny.SunExpress

/-!
# Zebras at every performance

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission

variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]

variable {w : Street g K L}

namespace Estate

variable (b : Estate w)

open scoped MotionKit

variable {b} [MotionKit] {S : Finset Nat.Primes} {s : Stage g.d.N}
    {o : b.Payroll}

namespace Performance

variable (p : b.Performance o)
include p

omit [MotionKit] in
private lemma bill (hS : g.S₀ ⊆ S) (s) (d : Donor K) (hd : d.p ∉ S) :
    (w.Q d (at_base hS hd)).Billing d (w.traffic S s) w.q S
      (w.r d (at_base hS hd)) (w.h S s d (at_base hS hd)) (b.a d (at_base hS hd)) o where
  ok := p.sunny.rOvation d _
  theta := p.sunny.theta d _
  lodge := p.comfort d _
  cash := p.cash d _
  fair := p.fair
  day := p.sunny.daytrip
  transit := (p.sunny.express hS s).toTransit
  gamma := (p.sunny.gen hS s).gOvation d hd
  relay := (p.sunny.gen hS s).relay d hd
  trial := p.trials S hS s d hd

variable {I : Type} {U : UFrame I}

private lemma album (hS : g.S₀ ⊆ S) {a : Spark g} {i : (w.G S s).Pad U}
    (ha : a.Short) (hi : (w.G S s).GApt (a.ramp I) i) (μ) :
    (w.traffic S s).Album o w.q S a i μ (b.fare S s a i μ) where
  transit := (p.sunny.express hS s).toTransit
  day := p.sunny.daytrip
  fair := p.fair
  horizontal := p.horizontal
  short := ha
  apt := hi
  charge d hd := by
    rw [fare_eq _ _ _ _ _ _ _ (at_base hS hd)]
    exact ((p.resilient hS s d hd).through ha hi μ).isCharge

  reads {J H V X M b t c v x _ _ _} ci runway eq f post hd := by
    rw [fare_eq _ _ _ _ _ _ _ hd]
    exact (bill p hS s x.d f.soars.prime).reads runway f ci eq post hd

lemma zebra : b.Zebra where
  pickup hS s d hd := (bill p hS s d hd).pickup
  crosswalk {_} hS _ {_ _ _ _} ha hi μ := (album p hS ha hi μ).crosswalk

end Performance
end Estate
end OAI.NumberTheory.Langlands.ArithmeticShtukas
