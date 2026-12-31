module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Long
public import OAI.NumberTheory.Langlands.LatticeModifications.Ramp

/-!
# Geographic scope of stations

* A regular year is indexed by `Acre` (list of commitments,
  shared reference) and ramp colors of that year.
* Generic years (at fixed stage and subtotal) are indexed
  just by ramp colors of that year.
* Eligibility along a frame: a nonempty palette, every name
  meeting the color condition. Any slots.
* In the regular case a `County` (absolute or long plan)
  specifies the list of commitments, reference and color condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable (g K I)

/-- Regular agenda choices shared by all names in a year. -/
@[ext] structure Acre where
  r : g.d.Leg → ℝ
  visits : List (Visit g K)

/-- Regular plan. -/
inductive County
  | absolute (p : AbsPlan g K)
  | long (p : LongPlan g K I)

variable {g K I}

structure Acre.DropsTo (x y : Acre g K) : Prop where
  ref : x.r = y.r
  sub : y.visits ⊆ x.visits

def AbsPlan.acre (p : AbsPlan g K) : Acre g K :=
  ⟨p.vista.r, p.visits⟩

def LongPlan.acre (p : LongPlan g K I) (i : I) : Acre g K :=
  ⟨p.r i, p.visits.map (fun v => v.stop i)⟩

/-- Palette condition. -/
structure Variegated {Leg : Type} {c : ClockData Leg}
    (P : (I → c.Color) → Prop) (x : Ramp c I) : Prop where
  nonempty : x.shape.Nonempty
  all : x.All P

namespace County

def acre : County g K I → I → Acre g K
  | absolute p => fun _ => p.acre
  | long p => p.acre

/-- Reference. -/
def r (c : County g K I) (i : I) := (c.acre i).r

def OK : County g K I → UFrame I → Prop
  | absolute p => fun _ => p.OK
  | long p => p.OK

def Color : County g K I → UFrame I → (I → g.clock.Color) → Prop
  | absolute p => p.Color
  | long p => p.Color

/-- Regular eligibility. -/
structure Eligible (c : County g K I) (U : UFrame I) (x : Ramp g.clock I) : Prop
    extends Variegated (c.Color U) x where
  ok : c.OK U

end County

/-- Generic palette eligibility. -/
abbrev Config.Variegated (g : Config F) (s : Stage g.d.N) (U : UFrame I) :=
  _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Variegated (g.Packet s U.f)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
