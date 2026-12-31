module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PathOps
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FlightFactor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Launching short sparks along paths

Remote eligibility and sample-wise host eligibility are given by
`SparkPlan` on the spun spark. We have a flight
specializing the original spark exactly to this spun spark.
The ensuing visit at the primary uses exactly the same folded clocks,
turns and motion as for straight exposure.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Lander

variable {L : Type} {W : UFrame L} {b : U.Branch V} {r : V.Reindex W}
    {x y : Lander g K s L} {v : L → Vista g K}
    {p : Spark g}

lemma Path.escapes (h : Path S W x y v) (hl : Late b r) :
    ∀ᶠ i in U.f, Lags.Escapes (b.over i) (x.k ∘ r) :=
  hl.mono fun _ hi => (h.primary.map ⟨r, hi⟩).escapes

lemma Path.exposure (h : Path S W x y v) (hl : Late b r)
    (hp : p.Short) :
    (Excursion.straight g s I x.d).Exposure S b (x.k ∘ r) (p.ramp I) (p.ramp J) :=
  hp.exposure h.prime (h.escapes hl)

variable (x b r p)

lemma straight_drives :
    (Excursion.straight g s I x.d).drives b (x.k ∘ r) = x.motion ∘ r :=
  funext fun _ => one_mul _

lemma twine_spin :
    g.Twine s b (x.motion ∘ r) (p.ramp I) (p.spin V (x.lag ∘ r)).toRamp where
  shape := rfl
  weft a _ := .of_forall fun i => tendsto_const_nhds.congr fun j => by
    change 0 = (p.atTurn _).colors a - g.clock.shift (g.lag s (x.motion (r j))) (p.colors a)
    simp [lag_motion]

lemma foldRamp_spin :
    (x.map r).visit.foldRamp (p.spin V (x.lag ∘ r)).toRamp = p.ramp J := by
  refine Ramp.ext rfl ?_
  funext j a
  change g.clock.shift (-x.lag (r j)) ((p.atTurn _).colors a) = p.colors a
  rw [p.atTurn_colors]
  exact g.clock.shift_neg_shift ..

end Lander
end OAI.NumberTheory.Langlands.ArithmeticShtukas
