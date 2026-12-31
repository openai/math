module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabinet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Screen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Desk
public import OAI.NumberTheory.Langlands.Chinaware

/-!
# Stations as screen sessions

Actual Alps readers are screen sessions, letting us identify them
across retakes. Work with a single era: a bare season (thin or wide),
or a fixed Maze at paid sessions.

Application recipe: flat and row pose desks definitionally equal
to these session desks; concrete annual parameters retrace literally.
The rows need to be honest arenas only almost everywhere.
`Cart.Screen.strand` constructs the Fubini comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Screen
open LatticeModifications PIT

variable {I : Type} {M : Machine I} (g : Screen M)

/-- Bare prices, defined explicitly pointwise so retaking
is literal. -/
def idle : g.Prices Idle :=
  fun _ b i => if b then (Plate.push ⊤ g.lamp.τ) i else (⊤ : Plate g.lamp) i

lemma reprint_idle {J : Type} (σ : J → I) :
    g.reprint g.idle σ = (g.retrace σ).idle := rfl

lemma idle_eq (f : Supply.Face) :
    g.idle = (bareOffice f g.toViewer).duo.cut := by
  funext d b
  cases b <;> rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Screen

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {D ι : Type}
variable {r : x.Forms t} {j : x.Season} {v : t.Valid}
variable {a : Arena x t s U f D ι}

open Cart

namespace Rise

/-- Annual reader parameters. -/
def Pose.screen (z : x.Pose v) (rd : x.RawD s r) (j : x.Season) :
    Screen (x.engine s r) where
  toViewer := j.viewer t s r
  paper := rd.paper v j.L
  store := rd.storage v j.L
  hall := z.heart j
  film i := (z.probe i).film (j.level i)
  factor i := z.adjust i (j.factor i)
  nonneg i := (z.positive i _ (j.pos i)).le
  level i _ := z.check i _

def Season.Vase.session (a : j.Vase s r U f D ι) (rd : x.RawD s r)
    (z : x.Pose v) (mark : I → Marker) :
    (z.screen rd j).Session D ι where
  seat := a.old.st
  duo := a.duo
  head := a.head
  mark := mark

lemma session_desk (a : j.Vase s r U f D ι) (rd : x.RawD s r)
    (z : x.Pose v) (mark : I → Marker) :
    (a.session rd z mark).desk U = a.poseDesk rd v z mark := rfl

/-! ### Checking the literal annual alignments -/

variable {J : Type} (σ : J → I)

def footage (x : Rise l y I) : Rise l y J where
  isle j := x.isle (σ j)
  cabin := x.cabin

def Pose.footage (z : x.Pose v) : (x.footage σ).Pose v where
  lens := z.lens
  probe j := z.probe (σ j)
  adjust j := z.adjust (σ j)
  positive j := z.positive (σ j)
  check j := z.check (σ j)

lemma RawD.footage (rd : x.RawD s r) :
    (x.footage σ).RawD s (t := t) (fun j => r (σ j)) :=
  fun j => rd (σ j)

lemma retrace_bare (z : x.Pose v) (rd : x.RawD s r) :
    (z.screen rd .bare).retrace σ =
      (z.footage σ).screen (rd.footage σ) .bare := rfl

lemma retrace_paid (z : x.Pose v) (rd : x.RawD s r) (H) :
    (z.screen rd (.paid H)).retrace σ =
      (z.footage σ).screen (rd.footage σ) (.paid (fun j => H (σ j))) := rfl

end Rise

namespace Arena

variable (a)

/-- Also session parameters (vary along rows). -/
abbrev session (z : x.Pose a.v) (mark) := a.vase.session a.rd z mark

variable {a}

/-- Active session for any honest docket. -/
theorem active (vit : a.Vitrified) {d : a.office.Docket}
    (honest : a.office.Honest a.old.st a.old.head d)
    (z : x.Pose a.v) (mark) :
    (a.session z mark).Active U d where
  valuable := vit.valuable
  stout := vit.stout
  honest := honest

end Arena

variable [VelocityKit.{0}]
variable {Flt : Fleet B.rates p} [JacketKit]

/-- Bare season, any height. -/
theorem Rise.Stay.active_bare {d : Deck U} (h : x.Stay t f d r)
    (c : t.DayRights s l y Flt) (H)
    (vit : (h.bare c H).Vitrified)
    (z : x.Pose c.amber.valid) (mark) :
    ((h.bare c H).session z mark).Active U (Screen.idle _) := by
  rw [Screen.idle_eq _ f]
  have hon : (h.bare c H).office.Honest _ _ _ :=
    Office.honest_duo (fun _ => vit.stout)
  exact Arena.active vit hon _ _

namespace Maze

open Wall Mitten Lander Teller Custodian

variable [PrintingKit] [Period.TillKit]
variable {w : m.Warranty s l Flt} {z : Island l y} {Z : Finset ℕ} {σ : Type}
variable {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
variable {M : Maze t w z L Q} {μ : Mist l y t}

/-- Paid season: maze prices on sales cabinet. -/
theorem Finance.active_paid (pay : M.Finance v)
    (k : Floor z U) {r : k.x.Forms t} (h : k.Tower μ f r)
    (adj : (pay.paid k h).old.st.Adjusted)
    (vit : (pay.paid k h).Vitrified)
    (o : k.x.Pose v) (mark) :
    ((pay.paid k h).session o mark).Active U (M.plates k r) :=
  Arena.active vit (pay.honest_plates h ⟨adj, fun _ => vit.stout⟩) _ _

variable {J : Type} {V : UFrame J} (π : J → I) (d : Deck V)

def Floor.footage (k : Floor z U) : Floor z V where
  deck := d
  cabin := k.cabin
  H j := k.H (π j)

omit [JacketKit] [PrintingKit] [Period.TillKit] in
/-- Literal annual price alignment, for maze sessions. -/
lemma reprint_plates (M : Maze t w z L Q) (k : Floor z U)
    (o : k.x.Pose v) {r : k.x.Forms t} (rd : k.x.RawD s r) :
    (o.screen rd k.paid).reprint (M.plates k r) π =
      M.plates (k.footage π d) (fun j => r (π j)) := rfl

end Maze
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
