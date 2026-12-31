module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.MotorAct
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.SafeRoad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Maker.MotorDriven
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trace

/-!
# Maker holonomy: same even changing the landing pad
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

lemma whirl_eq_safe
    (hi : G.GApt (p.ramp I) i) (hw : g.Weave s U h)
    {n} (bo : (u.weave (.id U) h).Boarded (G.gPatch (p.twirl U h).toRamp) i n)
    {k} (road : G.ByRoad D (g.district s I) p.slot
        (p.twirl U h) (p.palette U) (i.roll (.id _) n) i k) :
    u.whirl D p i h = D.emit (u.weave (.id U) h) p.face i.data n ≫ k := by
  rw [((w.rush U).byRoad_info road).2.2.2]
  obtain ⟨_, d⟩ := hw.driftTo
  let b := UFrame.Branch.id U
  have P := w.weavePact hw d b p.slot
  have a := w.roll_leg hp hw hi hi b
  have u0 : i.tempo.roll b = i.tempo := Tempo.roll_id _
  have f := P.delivers u0.le a
  have r : G.Here (g.district s I) p.slot i.tempo (p.twirl U h) (i.roll b n) :=
    ⟨⟨a.right.pal, bo.fits (a.ramp b)⟩, u0⟩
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

namespace Maker
variable {t : Maker G}
variable [Theme.GrowLaw] [CableKit] {q : Fuel}
    {u : Traffic R G (Stage.last g.N_pos)}
    (w : u.Transit D q S)
include w
variable {z : g.d.High → TimeGroup K}

lemma ByMotion.turn_eq {f} (he : g.Fixes z) (hf : t.ByMotion D u z f) :
    u.turn D t.p t.i z = f := by
  unfold ByMotion moved at hf
  rw [← Config.lag_last] at hf
  obtain ⟨n, bo, k, road, rfl⟩ := hf
  exact w.whirl_eq_safe t.short t.full (.const ((Config.stabilizes_last _).mpr he)) bo road

lemma ByMotion.unique {f h} (he : g.Fixes z) (hf : t.ByMotion D u z f) (hh : t.ByMotion D u z h) :
    f = h :=
  (hf.turn_eq w he).symm.trans (hh.turn_eq w he)

end Maker
end OAI.NumberTheory.Langlands.ArithmeticShtukas
