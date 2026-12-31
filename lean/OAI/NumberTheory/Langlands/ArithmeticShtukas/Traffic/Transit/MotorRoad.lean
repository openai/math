module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.MotorAct
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.RoadTrip

/-!
# Maker walk certification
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

namespace Transit

variable [Theme.GrowLaw] (w : u.Transit D q S)
    (hp : p.Short)
include w hp

variable [CableKit] {h : I → s.Packet → TimeGroup K}

lemma whirl_witness (hi : G.GApt (p.ramp I) i) (hw : g.Weave s U h) :
    ∃ n, (u.weave (.id U) h).Boarded (G.gPatch (p.twirl U h).toRamp) i n ∧
      ∃ f, G.ByRoad D (g.district s I) p.slot
          (p.twirl U h) (p.palette U) (i.roll (.id _) n) i f ∧
        u.whirl D p i h = D.emit (u.weave (.id U) h) p.face i.data n ≫ f := by
  obtain ⟨_, d⟩ := hw.driftTo
  let b := UFrame.Branch.id U
  have P := w.weavePact hw d b p.slot
  have a := w.roll_leg hp hw hi hi b
  have u0 : i.tempo.roll b = i.tempo := Tempo.roll_id _
  have f := P.delivers u0.le a
  have bo := f.board
  let n := (u.weave b h).board (G.gPatch (p.twirl U h).toRamp) i
  have r : G.Here (g.district s I) p.slot i.tempo (p.twirl U h) (i.roll b n) :=
    ⟨⟨a.right.pal, bo.fits (a.ramp b)⟩, u0⟩
  refine ⟨n, bo, _, (w.rush U).road r a.left, ?_⟩
  have step : (p.roll U U h).go D (u.weave b h) (g.district s I) i (pad p h i) =
      D.emit (u.weave b h) p.face i.data n ≫
        G.through D (g.district s I) p.slot (p.twirl U h) (p.twirl U h)
          (i.roll b n) (pad p h i) := by
    have right : G.Here (g.district s I) p.slot i.tempo (p.twirl U h) (pad p h i) := a.right
    rw [(w.rush U).journey_inc r right le_rfl, (w.rush U).inc_walk right.toAt]
    exact f.eq w.law bo
  have right : G.Here (g.district s I) p.slot i.tempo (p.twirl U h) (pad p h i) := a.right
  have v := location hp hi s
  change (p.roll U U h).go D (u.weave b h) (g.district s I) i (pad p h i) ≫
    G.through D (g.district s I) p.slot (p.twirl U h) (p.palette U) (pad p h i) i = _
  erw [step, Category.assoc, (w.rush U).journey_comp r right v]
  rfl

end Transit
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
