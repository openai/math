module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Wave
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot

/-!
# Returning waves with test signal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Telemetry

abbrev Tour (q p : Pole g K) := Wave g (.last g.N_pos) q.d p.d

variable {q p : Pole g K} {I : Type}

namespace Tour

variable (w : Tour q p I)

/-- Pilot at a wave sample; `w.v i` is its vista and `w.r i` its host. -/
def pilot (i : I) : Pilot q p where
  s := ⟨w.y.turns i, w.x.turns i⟩
  clear := w.clear i

def Returns (U : UFrame I) : Prop :=
  Extreme.Returns p.d.p q.d.p U.f (fun i => (w.pilot i).s)

structure Good (U : UFrame I) (b : Spark g) : Prop where
  ok : w.OK U
  fits : w.Fits b
  returns : w.Returns U
  valid (i) : (w.pilot i).Valid b

end Tour

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
