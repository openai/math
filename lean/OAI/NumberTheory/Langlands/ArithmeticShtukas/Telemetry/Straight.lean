module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Die

/-!
# Generic-to-regular year change of frame

An afterglow with a long appointment at q. For a straight
illumination of that booking, we have a geographic flight via
the motion of that appointment (or close enough), and can use
the straight exposure from the generic room at the corresponding
packet stage. All here uses the smallest horizontal level.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


lemma Sked.OK.drift {x : Sked g s q I} (h : x.OK U) :
    Tendsto (fun i => g.lag s (x.wind i) - x.l.lag i) U.f (𝓝 0) := by
  simpa only [Function.comp_def, Config.lag_mul, Config.lag_inv, Config.lag_one,
      Lander.lag_motion, sub_eq_add_neg]
    using ((g.continuous_lag s).tendsto 1).comp h.near

namespace Afterglow

def schedule (x : Afterglow g s q I) (h : I → s.Packet → TimeGroup K) :
    Sked g s q I := ⟨x.k, h⟩

structure Illumination (x : Afterglow g s q I) (b : Spark g)
    (f : V.Branch U) (h : I → s.Packet → TimeGroup K) : Prop where
  good : x.Good U b
  carries : ∃ c, x.land = .long c ∧ g.Flight g.S₀ s f h c
  ready : (x.schedule h).Ready f

namespace Illumination
variable {x : Afterglow g s q I} {b : Spark g}
    {f : V.Branch U} {h : I → s.Packet → TimeGroup K} (z : x.Illumination b f h)
include z

lemma fresh : Lags.Fresh f x.k := z.ready.fresh

lemma near : g.WindNear s f h x.l.motion := z.ready.near

lemma twine : g.Twine s f h (b.both J) (x.pal b) := z.ready.twine b

lemma expose (hb : b.Short) (hq : q.p ∉ g.S₀) :
    (Excursion.straight g s J q).Exposure g.S₀ f x.k (b.both J) (b.both I) :=
  Sked.exposure z.fresh hb hq


lemma near_drives :
    g.WindNear s f h ((Excursion.straight g s J q).drives f x.k) := by
  have e := (x.schedule h).drives f
  change (Excursion.straight g s J q).drives f x.k = x.l.motion at e
  rw [e]
  exact z.near

lemma late (N) : x.Late U N :=
  match z.carries with | ⟨_,e,_⟩ => z.good.late e _

lemma late_after (N j) : x.Late (f.over j) N :=
  booking_of_escapes (z.fresh j) N

lemma fly (hq : q.p ∉ g.S₀) : g.Flyable g.S₀ s f h := z.ready.fly hq

lemma drift :
    Tendsto (fun i => g.lag s (h i) - x.land.r i) U.f (𝓝 0) :=
  z.good.ref.symm ▸ z.ready.ok.drift

end Illumination
end Afterglow

variable {b : Spark g}

lemma Sked.Ready.illumination {f : V.Branch U} {x : Sked g s q I}
    (h : x.Ready f) (hb : b.Short) (hq : q.p ∉ g.S₀) :
    x.glow.Illumination b f x.wind :=
  ⟨h.ok.glow hb, ⟨_, rfl, h.flight hq⟩, h⟩

lemma Wave.Ready.illumination {f : V.Branch U} {w : Wave g s q p I}
    (h : w.Ready f) (hb : b.Short) (hq : q.p ∉ g.S₀) (hp : p.p ∉ g.S₀) :
    w.glow.Illumination b f w.sked.wind :=
  ⟨h.ok.glow hb, ⟨_, rfl, h.pair_flight hq hp⟩, h.sked⟩


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
