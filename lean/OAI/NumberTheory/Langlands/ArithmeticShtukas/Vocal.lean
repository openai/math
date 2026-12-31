module

import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Verse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.ROvation.LagShelf

/-!
# Solo sparkle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply

variable {b : Spark g} {k : g.d.High → ℤ} {d : Donor K} {v : Vista g K}

lemma Vista.Call.showsSolo (h : v.Call d k) : (v.soloPlan d k).Shows d k :=
  ⟨Or.inr (List.mem_singleton.mpr rfl), h.safe, h.nonneg, h.mono, h.restores⟩

namespace Spark

lemma rotated_fold (a) :
    g.clock.fold d.p (g.d.highFold k) ((b.rotated d k).colors a) = b.colors a := by
  rw [Spark.rotated, Spark.atTurn_colors, ← Lists.lag_highFold, g.clock.fold_shift]

lemma rotated_view : FoldView d k ((b.rotated d k).palette mainU) b.colors :=
  fun _ a _ => rotated_fold a

lemma Short.all_range (h : b.Short) (d : Donor K) (a) :
    g.d.Range g.clock d.P (b.colors a) :=
  (h.short a).range.mono (Lists.half_le_log d.p.property.one_lt)

lemma spot (b : Spark g) (U : UFrame I) : SpotLit U b.face (b.ramp I) :=
  SpotLit.full (x := b.ramp I) (b.stars U) b.slots

end Spark
end OAI.NumberTheory.Langlands.ArithmeticShtukas
