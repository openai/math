module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Motor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit

/-!
# Motor alternate route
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

lemma roll_leg (hw : g.Weave s V h)
    (hi : G.GApt (p.ramp I) i) (hj : G.GApt (p.ramp J) j) (b : U.Branch V) :
    Tandem.Leg (g.district s I) (g.district s J) p.slot (g.Weft s b h)
      i.tempo j.tempo (p.roll U V h) i (pad p h j) where
  left := location hp hi s
  right := Classical.epsilon_spec
    ((w.rush V).here_exists (hp.twirl_pal hw) (location hp hj s).valid)
  weld := Spark.roll_weld

variable [CableKit]

lemma motor_tail (hw : g.Weave s V h)
    (hi : G.GApt (p.ramp I) i) (hj : G.GApt (p.ramp J) j) (t : i.tempo.roll b ≤ j.tempo)
    {z : J → Col → g.clock.Color} {k : G.Pad V}
    (a : Tandem.Leg (g.district s I) (g.district s J) p.slot (g.Weft s b h)
      i.tempo j.tempo ⟨p.palette U, z⟩ i k) :
    u.motor D b p h i j =
      Tandem.tail ⟨p.palette U, z⟩ D (u.weave b h) (g.district s J) p.slot
        i k (p.palette V) j := by
  obtain ⟨_, d⟩ := hw.driftTo
  have eq := (w.weavePact hw d b p.slot).retarget t a (w.roll_leg hp hw hi hj b)
    (location hp hj s)
  rw [(w.rush U).through_id a.left.toAt, Category.id_comp] at eq
  exact eq

end Transit
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
