module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.Mobile
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tandem.Pact.TailTriangle

/-!
# Motor composition with movement error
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

variable [CableKit] {M : Type} {Z : UFrame M} {b' : V.Branch Z}
    {h' h'' : M → s.Packet → TimeGroup K} {k : G.Pad Z}

lemma motor_splice (hw : g.Weave s V h) (hw' : g.Weave s Z h') (hw'' : g.Weave s Z h'')
    (near : g.WindNear s b' ((h ∘ b'.base) * h') h'')
    (both : g.WindNear s (b.trans b') ((h ∘ b'.base) * h') h'')
    (hi : G.GApt (p.ramp I) i) (hj : G.GApt (p.ramp J) j) (hk : G.GApt (p.ramp M) k)
    (t : i.tempo.roll b ≤ j.tempo) (t' : j.tempo.roll b' ≤ k.tempo) :
    u.motor D b p h i j ≫ u.motor D b' p h' j k =
      u.motor D (b.trans b') p h'' i k := by
  obtain ⟨_, d⟩ := hw.driftTo
  obtain ⟨_, d'⟩ := hw'.driftTo
  obtain ⟨_, d''⟩ := hw''.driftTo
  have a := w.roll_leg hp hw hi hj b
  have c := w.roll_leg hp hw' hj hk b'
  have a' := w.roll_leg hp hw'' hi hk (b.trans b')
  have e := (w.weavePact hw d b p.slot).triangle (w.weavePact hw' d' b' p.slot)
    (w.weavePact hw'' d'' (b.trans b') p.slot) (w.splice hw hw' hw'' both)
    t t' a c (z := (p.twirl Z h'').colors)
    ⟨a.right, a'.right, Spark.twirl_weld (p := p) near⟩ a' (location hp hk s)
  exact e

lemma motor_comp (hw : g.Weave s V h) (hw' : g.Weave s Z h')
    (hi : G.GApt (p.ramp I) i) (hj : G.GApt (p.ramp J) j) (hk : G.GApt (p.ramp M) k)
    (t : i.tempo.roll b ≤ j.tempo) (t' : j.tempo.roll b' ≤ k.tempo) :
    u.motor D b p h i j ≫ u.motor D b' p h' j k =
      u.motor D (b.trans b') p ((h ∘ b'.base) * h') i k :=
  w.motor_splice hp hw hw' ((hw.map b'.reindex).mul hw') .refl .refl hi hj hk t t'

end Transit
end Traffic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
