module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Flew
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Pact.TailTriangle

/-!
# Spin then fly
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

variable {p : Spark g} {d d' : J → g.d.Leg → ℝ} {t : Tempo V}
    {i : G.Pad U} {j j' : R.Pad V}

open _root_.CategoryTheory

lemma Transit.into_arc [Theme.GrowLaw] [CableKit]
    {k : I → s.Packet → TimeGroup K} {h' : J → s.Packet → TimeGroup K}
    (w : u.Transit D q S) (a : Runway G b p i t)
    (f : Flew R S b t p h c d j) (f' : Flew R S b t p h' c d' j')
    (hw : g.Weave s U k) (near : g.WindNear s b h ((k ∘ b.base) * h')) :
    u.motor D (.id U) p k i i ≫ u.arc D b p i h' c d' j' =
      u.arc D b p i h c d j ≫
        R.through D (County.long c).district p.slot (p.spin V d) (p.spin V d') j j' := by
  obtain ⟨_, hk⟩ := hw.driftTo
  obtain ⟨_, hf⟩ := f.flight.driftTo f.ok
  obtain ⟨_, hf'⟩ := f'.flight.driftTo f'.ok
  have ch := w.taxi hw (f'.flight.flyable f'.ok) (f.flight.flyable f.ok) near.symm
  have key : Ramp.Weld (g.Weft s b h') (p.twirl U k).toRamp (p.spin V d).toRamp := by
    intro z hz
    rw [Spark.twirl_col]
    exact Config.Weft.relag_iff.mpr (near.weft (f.twine.weft z hz))
  have l := w.roll_leg a.short hw a.apt a.apt (.id U)
  have next := w.flyPact f'.flight f'.ok hf' p.slot

  have e := (w.weavePact hw hk (.id U) p.slot).triangle next
    (w.flyPact f.flight f.ok hf p.slot) ch (Tempo.roll_id _).le a.time
    l (f'.leg a) (z := (p.spin V d).colors)
    ⟨l.right, f.endpt, key⟩ (f.leg a) (f'.leg a).right
  rw [next.tail_go (f'.leg a)] at e
  exact e

end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
