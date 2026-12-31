module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Dot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Doors
import OAI.NumberTheory.Langlands.ArithmeticShtukas.StarPower
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore

/-!
# Backlight: terminal palette reads the center by nominality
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

namespace Gov.Radiant

variable {q : Fuel} {p : Spark g}

lemma glow (rad : G.Radiant D U (g.district s I))
    (l : D.BasicLaw) (n : G.Noon U q (g.district s I)) (hp : p.Short) :
    G.Threshold D U (G.gPatch (p.ramp I)) {p.hub} p.face p.face where
  large := n.full (hp.variegated U s)
  le := Ramp.LE.sub (p.dot_le U)
  ne := p.dot_nonempty U
  licenses he hc ok := by
    have sub := Ramp.LE.sub (p.dot_le U)
    have el : (g.district s I).Eligible U (p.ramp I) := hp.variegated U s
    have z := (n.mature el he.toUnder ok hc el.nonempty).grown
    refine ⟨sub, p.dot_slots U,
      (n.mature el he.toUnder ok (fun _ a => sub.trans (hc _ a)) (p.dot_nonempty U)).grown,
      z, ?_⟩
    have t := hp.packet_pal U s
    have paint : Paints U (g.district s I).r (p.palette U).toRamp p.colors := by
      intro a _
      change Tendsto (fun _ => g.clock.shift (-0) (p.colors a)) _ _
      simpa only [neg_zero, ClockData.shift_zero] using
        (tendsto_const_nhds (x := p.colors a) (f := U.f))
    have b := rad.nominal (i := p.slot) el he.toUnder ok t
      (show p.palette U ≤ p.palette U from le_rfl) hc paint
    have h : StarPower.Has p.colors p.star p.slot p.center := ⟨p.colors_name⟩
    exact b.admits (l.base.bench z) (Face.safe_route ..) (fun _ => zero_lt_one) h.hub

end Gov.Radiant
end OAI.NumberTheory.Langlands.ArithmeticShtukas
