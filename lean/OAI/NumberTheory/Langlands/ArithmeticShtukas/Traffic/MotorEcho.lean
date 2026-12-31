module

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.Mobile
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.GEcho
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Court
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Tracks

/-!
# Acceleration decomposition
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

namespace Traffic

variable {u : Traffic R G s} {q : Fuel}
variable {b : U.Branch V} {h : J → s.Packet → TimeGroup K}
    {δ : g.d.Leg → ℝ} {c : LongPlan g K J}

variable {p : Spark g} {i : G.Pad U} {j : G.Pad V}
open _root_.CategoryTheory

private abbrev pair (p : Spark g) (U : UFrame I) (V : UFrame J) : Tandem g U V :=
  ⟨p.palette U, (p.palette V).colors⟩

omit [Serre.Available] [TopologicalSpace K] [GalCompact K] [Evaluators K] in
private lemma pair_leg (hp : p.Short)
    (hi : G.GApt (p.ramp I) i) (hj : G.GApt (p.ramp J) j) (b : U.Branch V) :
    Tandem.Leg (g.district s I) (g.district s J) p.slot (g.Weft s b (K := K) 1)
      i.tempo j.tempo (pair p U V) i j where
  left := location hp hi s
  right := location hp hj s
  weld := by
    intro a _
    change g.Weft s b (K := K) 1 (fun _ => p.colors a) (fun _ => p.colors a)
    exact Eventually.of_forall fun _ => tendsto_const_nhds.congr (fun j => by
      change 0 = p.colors a - g.clock.shift (g.lag s (K := K) 1) (p.colors a)
      rw [Config.lag_one, ClockData.shift_zero, sub_self])


namespace Transit

variable [Theme.GrowLaw] (w : u.Transit D q S)
    (hp : p.Short)
include w hp

variable [CableKit]

lemma motor_echo (hi : G.GApt (p.ramp I) i) (hj : G.GApt (p.ramp J) j)
    (t : i.tempo.roll b ≤ j.tempo) :
    u.motor D b p 1 i j =
      D.echo (G.years I) b.reindex p.face i.data ≫
        D.walk (G.years J) (G.gPatch (p.ramp J)) p.face p.face (G.gEcho b i) j := by
  have hw : g.Weave s V (K := K) 1 := .one
  obtain ⟨_, d⟩ := hw.driftTo
  have P := w.weavePact hw d b p.slot
  have a := pair_leg (s := s) (K := K) hp hi hj b
  have bo : (u.weave b 1).Boarded (G.gPatch (p.ramp J)) i (i.data.pull b.base) :=
    ⟨(Gov.gEcho_apt hi b).works, (w.rest b).links i.data⟩
  have f := P.delivers t a
  have e := w.law.replay.trivial (w.rest b) (f.air bo)
  have e₁ := f.eq w.law bo
  rw [e] at e₁
  exact (w.motor_tail hp hw hi hj t a).trans ((P.tail_go a).trans e₁)

lemma motor_id (hi : G.GApt (p.ramp I) i) :
    u.motor D (.id U) p 1 i i = 𝟙 _ := by
  have gnd := (w.rush U).full (hp.variegated U s)
  have e : D.echo (G.years I) ((UFrame.Branch.id U).reindex) p.face i.data = 𝟙 _ :=
    w.law.replay.id (gnd.grown hi)
  rw [w.motor_echo hp hi hi (Tempo.roll_id _).le, e]
  unfold Gov.gEcho
  rw [Tempo.roll_id, Category.id_comp]
  exact (gnd.tracks w.law.toBasicLaw).id hi

end Transit
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
