module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Die
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Contest

/-!
# Campaign as race frames

`U` lags, `V` primes. Everything else as `Die.lean`.
Both `year` and `epoch` use the main speed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {s : Stage g.d.N} {q p : Donor K} {S : Finset Nat.Primes}
variable {I J : Type} {U : UFrame I} {V : UFrame J}


open Supply

/-- Specialization of the SSP race frames. -/
abbrev dial (U : UFrame I) (V : UFrame J) : SSP.RaceFrames :=
  ⟨MainIdx, J, I, MainIdx, mainU, V, U, mainU⟩

lemma cup_ci : (cupF U).CI := by
  let := main_ci
  unfold cupF; infer_instance

lemma dial_field_ci : (dial U V).fieldF.CI := by
  let := cup_ci (U := U)
  change (V.bind fun _ => cupF U).CI
  infer_instance

lemma dial_table_ci {Δ} (D : UFrame Δ) : ((dial U V).tableF D).CI := by
  let := head_ci V D
  change ((headF V D).bind fun _ => cupF U).CI
  infer_instance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
