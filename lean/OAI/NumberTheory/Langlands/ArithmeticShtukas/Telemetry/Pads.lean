module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Die
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad

/-!
# Station itinerary

Literal syntax common to both parts of the argument:

* movement of measurements (Lite)
* movement of the payload interpretation (wage)

The journey has a sampling component (fast year speed) and a
component of motion (at slower speed). In the lab case, the motion
factors through an upgraded generic case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

open LatticeModifications Filter Topology
open Supply Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {R : RGov g K L} {G : GGov g L} {s : Stage g.d.N}

variable {q p : Donor K} {I J : Type} {U : UFrame I} {V : UFrame J}
variable {G₀ : GGov g L}


section
variable (G₀) (b : Spark g)

/-- Generic main speed station. -/
def foyer : G₀.Pad mainU :=
  ⟨b.union, mainTempo, 0,
    Classical.epsilon ((G₀.gPatch (b.both MainIdx)).OK
      {(⟨mainTempo, b.union, 0⟩ : Card mainU)})⟩

end

variable (R)

section Speed

/-- Lag `i`, main speed. -/
def Wave.stopPad (b : Spark g) (w : Wave g s q p I) (i : I) : R.Pad mainU :=
  ⟨b.union, mainTempo, 0,
    let z := w.flash i MainIdx
    Classical.epsilon ((R.rPatch z.land (z.pal b)).OK
      {(⟨mainTempo, b.union, 0⟩ : Card mainU)})⟩

variable (U V) {Δ : Type}

def Wave.cupPad (b : Spark g) (w : Wave g s q p I) : R.Pad (cupF U) :=
  ⟨b.union, cupTempo U, 0, fun x => (w.stopPad R b x.1).data x.2⟩


def Wave.labFast (b : Spark g) (w : Wave g s q p I) : R.Pad (labF U) :=
  ⟨b.union, labTempo U, 0, fun x => (w.cupPad R U b).data x.2⟩

def tableFast (D : UFrame Δ) (b : Spark g)
    {field : J → Donor K} (ws : ∀ j, Wave g s q (field j) I) :
    R.Pad (tableF U V D) :=
  ⟨b.union, tableTempo U V D, 0, fun x => ((ws x.1.2.2).cupPad R U b).data x.2⟩

end Speed

variable {R} (U V)

/-- Shift from the foyer to the upgraded generic pad. -/
abbrev Upgrade.shift (e : Upgrade G₀ G) := e.inc mainU

def Upgrade.dais (e : Upgrade G₀ G) (b : Spark g) : G.Pad mainU :=
  (foyer G₀ b).roll (.id _) (e.shift.board (G.gPatch (b.both _)) (foyer G₀ b))

abbrev Wave.labShift (u : Traffic R G s) (w : Wave g s q p I) :=
  u.fly (labBranch U) w.lab.sked.wind

/-- Boarded from the upgraded dais in the chamber with only the `p` appointment. -/
def Wave.labSlow (e : Upgrade G₀ G) (u : Traffic R G s) (b : Spark g)
    (w : Wave g s q p I) : R.Pad (labF U) :=
  (e.dais b).roll (labBranch U) ((w.labShift U u).board
    (R.rPatch (.long w.lab.one) (w.lab.glow.pal b)) (e.dais b))


variable {Δ : Type} (D : UFrame Δ) (u₀ : Traffic R G₀ s)
  {field : J → Donor K}

abbrev tableShift (ws : ∀ j, Wave g s q (field j) I) :=
  u₀.fly (tableBranch U V D) (timing ws Δ).wind

def tableSlow (b : Spark g) (ws : ∀ j, Wave g s q (field j) I) : R.Pad (tableF U V D) :=
  let z := (timing ws Δ).glow
  (foyer G₀ b).roll (tableBranch U V D) ((tableShift U V D u₀ ws).board
    (R.rPatch z.land (z.pal b)) (foyer G₀ b))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
