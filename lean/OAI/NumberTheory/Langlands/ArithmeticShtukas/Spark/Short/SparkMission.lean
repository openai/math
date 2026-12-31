module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Straight exposure on a short spark

At this special palette, we can use an unshifted exposure to any good
donor and keep the folded clocks identically the original ones.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Spark

variable {p : Spark g}

lemma Short.packet (hp : p.Short) (U : UFrame I) (s : Stage g.d.N) (a) :
    g.Packet s U.f (fun _ => p.colors a) :=
  ⟨_, tendsto_const_nhds, (hp.short a).range.regular.packets _⟩

lemma Short.variegated (hp : p.Short) (U : UFrame I) (s : Stage g.d.N) :
    g.Variegated s U (p.ramp I) :=
  ⟨p.nonempty, fun a _ => hp.packet U s a⟩

lemma Short.packet_pal (hp : p.Short) (U : UFrame I) (s : Stage g.d.N) :
    (p.palette U).Pal p.slot (g.Packet s U.f) :=
  p.pal U (hp.packet U s)

lemma Short.straight (hp : p.Short) (U : UFrame I) (s : Stage g.d.N)
    {d : Donor K} (hd : d.p ∉ S) :
    (Excursion.straight g s I d).Eligible S U (p.ramp I) where
  ok := Excursion.straight_ok hd
  nonempty := p.nonempty
  all a _ := Excursion.straight_color.mpr
    ⟨p.colors a, tendsto_const_nhds,
      (hp.short a).range.mono (Lists.half_le_log d.p.property.one_lt)⟩

lemma Short.exposure (hp : p.Short) {d : Donor K} (hd : d.p ∉ S)
    {b : U.Branch V} {k : J → s.Packet → ℤ}
    (hk : ∀ᶠ i in U.f, Lags.Escapes (b.over i) k) :
    (Excursion.straight g s I d).Exposure S b k (p.ramp I) (p.ramp J) where
  eligible := hp.straight U s hd
  escapes := hk
  redo := by
    simp only [Excursion.hues, Excursion.straight, Config.relagRamp_one]
    exact ⟨rfl, fun a _ => .of_forall fun _ =>
      tendsto_const_nhds (x := p.colors a)⟩

end Spark
end OAI.NumberTheory.Langlands.ArithmeticShtukas
