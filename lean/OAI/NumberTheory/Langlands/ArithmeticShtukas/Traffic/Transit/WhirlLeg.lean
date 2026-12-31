module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.MotorAct
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ParadeRhythm.Rhythm

/-!
# Whirl via a twirled stop
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {r : ParadeRhythm X V U} {p : Spark g} {i j : G.Pad U}
    {h : I → s.Packet → TimeGroup K} {δ : g.d.Leg → ℝ}

namespace Traffic.Transit

open Lab _root_.CategoryTheory
variable {q : Fuel} {u : Traffic R G s} (w : u.Transit D q S)
include w

variable {t : Tempo U} (hw : g.Weave s U h)
    (hi : G.Here (g.district s I) p.slot t (p.palette U) i)
    (hj : G.Here (g.district s I) p.slot t (p.twirl U h) j)
include hw hi hj

lemma delivers (d : g.DriftTo s U h 0 δ) :
    (u.weave (.id U) h).Delivers (G.coupon I) (G.coupon I) g.dimensions
      (G.gPatch (p.twirl U h).toRamp) p.face p.face i j (g.clock.vol δ) := by
  rw [← slotScale_single (F := p.face) (g.clock.vol δ) hi.pal.slots]
  exact (w.weavePact hw d (.id U) p.slot).delivers (Tempo.roll_id t).le
    (x := p.roll U U h) ⟨hi, hj, Spark.roll_weld⟩


lemma whirl_eq [Theme.GrowLaw] [CableKit] (hp : p.Short) :
    u.whirl D p i h =
      D.dispatch (u.weave (.id U) h) (G.gPatch (p.twirl U h).toRamp)
        p.face p.face i j ≫
      G.through D (g.district s I) p.slot (p.twirl U h) (p.palette U) j i := by
  have := hi.time
  subst t
  exact w.motor_tail hp hw hi.apt hi.apt (Tempo.roll_id _).le
    (z := (p.twirl U h).colors) ⟨hi, hj, Spark.roll_weld⟩

end Traffic.Transit
end OAI.NumberTheory.Langlands.ArithmeticShtukas
