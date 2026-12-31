module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FlightFactor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Probe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Road

/-!
# Landfall: the booking retained in a generic-to-regular flight

We only need this in a special case. The county campaign is
booked at the *exact* lag of the lander of the generic campaign.
In particular both have zero limiting drift; their near and probe
weathers consult one and the same terrain. We still allow the
motion to deviate from the exact drive (a closeness condition).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type}

variable {J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Finset Nat.Primes} {Pr : Price g K} {b : U.Branch V} {r : Stage g.d.N}
variable {a : Glade g K} {x : Ramp g.clock I} {s : Sign} {fc : Col → g.clock.Color}

/-- The regular booking at the probe's lander. -/
abbrev Glade.shadow (a : Glade g K) (k : J → r.Packet → ℤ) : Pass g K J where
  v := ⟨a.d,fun j => k j ∘ r.pack⟩
  d := 0
  D := a.D
  card := a.card
  hi := a.hi

/-- Landfall at a regular donor along a flight. Only concerns
the lag and the motion; flight licensing is separate. -/
structure Landfall (a : Glade g K) (x : Ramp g.clock I) (b : U.Branch V)
    (k : J → r.Packet → ℤ) (wind : J → r.Packet → TimeGroup K)
    (c : County g K J) (y : Ramp g.clock J) : Prop where
  fresh : Lags.Fresh b k
  folds : (a.shadow k).v.foldRamp y = x.reindex b.base
  ref : c.r = (a.shadow k).v.lag
  near : g.WindNear r b wind ((Excursion.straight g r I a.d).drives b k)

namespace Landfall
variable {k : J → r.Packet → ℤ} {wind : J → r.Packet → TimeGroup K}
variable {c : County g K J} {y : Ramp g.clock J}
variable (h : Landfall a x b k wind c y)
include h

theorem shape : x.shape = y.shape :=
  (congrArg Ramp.shape h.folds).symm

theorem colors (j z) :
    g.clock.shift (-(c.r j)) (y.colors j z) = x.colors (b.base j) z := by
  rw [h.ref]
  exact congrArg (fun z' => z'.colors j z) h.folds

theorem terrain {δ} (l : g.setup.Scope δ) :
    probeTerrain l x b k = ((a.shadow k).v.hover y l).base := by
  unfold probeTerrain
  rw [← h.folds]
  rfl

theorem current :
    Current b x.shape (settlementSchedule 0 x) (settlementSchedule c.r y) 0 := by
  apply Current.visit (l := 0) (by rw [sub_self]; exact tendsto_const_nhds)
  intro z _
  refine .of_forall fun j => ?_
  change g.clock.shift (-(c.r j)) _ = g.clock.shift (-0) _
  rw [neg_zero,ClockData.shift_zero]
  exact h.colors j z

end Landfall

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
