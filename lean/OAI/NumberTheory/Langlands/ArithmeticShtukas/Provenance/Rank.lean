module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Docket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad

/-!
# Approved rank stations

Hold fixed the config `g` (embedding, lists, etc.) and the
floor `G` assigning mechanics and licensing.
Fully separated packets only.

Coordinates are palette and speed. Names are indexed by supply
indices at one slot. We will use the limiting colors in speaking of
the polarization map. (Palette columns have yearly values, converging
to colors with strict margins within each packet; includes literal
constant colors. Frame `mainU`.)

Desk policy: `rankRoll`, main speed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

/-- Packet stage at full separation. -/
abbrev loose (g : Config F) := Stage.last g.N_pos

abbrev Parlor (g : Config F) :=
  Palette g.clock mainU

/-- Good (unary) rank palette. -/
structure Allowed (x : Parlor g) : Prop extends
    g.Variegated (loose g) mainU x.toRamp where
  unary : ∃ n, x.shape.slots = {n}

/-- Only one tempo on the rank floor. -/
def fixedBand : TempoBand mainU where
  time t := t.Valid ∧ t = mainTempo
  valid h := h.1
  mix := by
    rintro _ _ ⟨h,rfl⟩ ⟨_,rfl⟩ _
    exact ⟨h,rfl⟩

variable (G : GGov g L)

/-- Approved desks in `x`. -/
def rankRoll (x : Parlor g) :=
  docket (G.gPatch x.toRamp) fixedBand x.shape

/-- Single-pad station at full face of this palette. -/
structure OpenPad (x : Parlor g) (i : G.Pad mainU) : Prop where
  allowed : Allowed x
  member : Board (rankRoll G x) i
  face : i.pal = x.shape

/-- Venue at a single-pad station. -/
abbrev salon [Serre.Available.{0}] (D : Depot L) (x : Parlor g) (i : G.Pad mainU) :=
  G.hub D x.shape i

/-- First station contract. -/
def RankSafe : Prop :=
  ∀ x : Parlor g, Allowed x →
    ValidRoll (rankRoll G x) (G.years _) (G.coupon _) g.dimensions x.shape

variable {G} {x : Parlor g} {i : G.Pad mainU}

lemma OpenPad.time (hi : OpenPad G x i) :
    fixedBand.time i.tempo :=
  hi.member.1.all i.card (Finset.mem_singleton_self _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
