module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current
public import OAI.NumberTheory.Langlands.LatticeModifications.Daybreak

/-!
# Horizontal days
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

namespace Gov

/-- Fiberwise control of all scales, before and after any epoch. -/
def Exact (H : Gov g W L) (q : Fuel) (r : W → g.d.Leg → ℝ) : Prop :=
  ∀ w F c, (H.bureau.request w F c).scale = q.regulator (Schedule.prefab (r w) c)

/-- Maturity and solvability with gauge alignment. -/
structure Noon (H : Gov g W L) (U : UFrame I) (q : Fuel) (d : District g W I)
    : Prop where
  settled : H.bureau.Settled U d
  mature : H.Mature U d
  scale (x : Ramp g.clock I) : (H.bureau.patch d x).Fueled U q (settlementSchedule d.r x)

end Gov

structure RUp (R : RGov g K L) (q : Fuel) : Prop where
  exact : R.Exact q Acre.r
  charter : R.bureau.RCharter
  mature {I : Type} (U : UFrame I) (c : County g K I) : c.OK U → R.Mature U c.district

structure GUp (G : GGov g L) (q : Fuel) (s : Stage g.d.N) : Prop where
  exact : G.Exact q 0
  charter : G.bureau.GCharter s
  mature {I : Type} (U : UFrame I) : G.Mature U (g.district s I)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
