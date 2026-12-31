module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SparkPlan

/-!
# Lag geometry of return extremes

Nonvanishing descent uses gap witnesses at a suitable sequence of lags over `p` (and
one fixed split donor `q`). This file defines the timing requirements, the absolute
stations featuring both visits, and palette admissibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

/-- Paired return itinerary. -/
structure Wave (g : Config F) (s : Stage g.d.N) (q p : Donor K) (I : Type) where
  turnL : I → s.Packet → ℤ
  turnR : I → s.Packet → ℤ
  clear : I → Donor K

variable {s : Stage g.d.N} {q p : Donor K} {I : Type}

namespace Wave

variable (w : Wave g s q p I)

def x : Lander g K s I := ⟨q, w.turnL⟩
def y : Lander g K s I := ⟨p, w.turnR⟩

def v (i : I) : Vista g K := ⟨w.x.lag i, w.clear i⟩

def r : I → AbsPlan g K := w.x.host w.y w.v

structure OK (U : UFrame I) : Prop where
  left : w.x.Parks w.y U w.v
  right : w.y.Parks w.x U w.v
  close : Tendsto (fun i => w.x.motion i * (w.y.motion i)⁻¹) U.f (𝓝 1)
  ok (i : I) : (w.r i).OK

def Fits (b : Spark g) : Prop :=
  ∀ i, (b.atTurn (w.x.lag i)).All (w.r i).Fits

end Wave
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
