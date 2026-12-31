module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Motor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Direct

/-!
# Setting of the measurements

Over main year, go to infinity along a ray of powers; next take
width to infinity. These indices specify the terrain. Then, to make
final supplies, pad with fresh time. Final frame for the whole shoot.

Taking limits starts, of course, with the innermost coordinate.
-/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


/-- Main year, then lag power parameter. -/
abbrev Round := Σ _ : MainIdx, ℕ

abbrev rounds : UFrame Round :=
  mainU.bind fun _ => UFrame.omega

abbrev waitLag : mainU.Branch rounds :=
  .left _ _

/-- Year, power parameter, then width parameter. -/
abbrev Take := Draw.Ix Round

abbrev takes : UFrame Take :=
  Draw.frame rounds

/-- Taking padding time after that too. -/
abbrev Run := Rush.StageIdx Take

abbrev batch : UFrame Run :=
  Rush.stage takes

abbrev padding : takes.Branch batch :=
  .left _ _

/-- Lag, width, padding. -/
abbrev schedule : mainU.Branch batch :=
  (waitLag.trans (Draw.after _)).trans padding

/-- Width with a common multiplier. -/
def width (c : Multiplier) : Take → ℝ :=
  Draw.width (fun _ => c)

/-- Power per high leg (from 1). -/
def turns (g : Config F) (r : Round) (j : g.d.High) : ℤ :=
  ((j.val + 1) * r.2 : ℕ)

variable {p₀ : Nat.Primes} (Q : Service g.setup L p₀)

/-- Terrain on the original signature (no crossing).
Folded colors original; tags use specified powers.
Technically pass high leg through `pack` at fully separated stage; identity.
-/
def terrain (p : Spark g) (r : Take) :=
  g.plainLag Q.scope (turns g r.1 ∘ (loose g).pack) p.colors

variable [Serre.Available.{0}]

/-- The film dials packaged in a service give buttons for each
actual year. See `Q.dials`.
Type of exposure shift from rank to actual with this schedule. -/
abbrev Exposure (G : GGov g L) (c : Multiplier) :=
  Shift (G.years _) schedule (Q.film.finalYears (width c))

/-- Type of a fee schedule at stills. -/
abbrev Fees (D : Depot L) (p : Spark g) (c : Multiplier) :=
  ∀ r : Take, (Q.film.terminal D p.face p.face (terrain Q p r) (width c r)).C.Obj → ℂ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
