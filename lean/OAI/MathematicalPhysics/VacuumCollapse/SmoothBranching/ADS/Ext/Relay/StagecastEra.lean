module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastUnary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTailor

/-!
# Pair criteria and regions

See `Spark.Criteria` for orientation and manuscript
references, especially for the pairing conditions
(`Pledge`). Here we go all through the layers and
provide also location checks. For example, in the weak
case, roll and slip agreement are required; we ask for
agreement even for certain sharp pose tests.

`Era` assembles the obligations on the seven layer
constructions. It does not demand the pair tests for
the glider layer against itself; these are combined
with further pose checks in `Finale`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo
open Spark Stave

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Within year or across consecutive years. -/
def Versus (g : Ensemble) (d : Bool) (a : Take) (d' : Bool) (b : Take) : Prop :=
  (d = d' ∧ b.cell < a.cell ∧ a.crop = b.crop ∧ a.short = b.short) ∨
  (g.pair ∧ d = false ∧ d' = true ∧ a.short = false ∧
    (a.crop = .lower ↔ b.crop = .lower) ∧ a.crop ≠ .lite)

/-- Pair criterion in snapshots, first pen against
one wing. The bond (`Bond`) selects weak or strong and
the roll if weak. -/
structure Pledge (c d : Costume K) (i : Bool) (B : Spark.Bond K) : Prop where
  strong : B.weak = false → ∀ e v, Strong (c.h + d.h) c.short (c.half e v) (d.half i v)
  weak : B.weak = true → ∀ e v, Weak (c.h + d.h) c.gear.pitch (c.half e v) (d.half i v)
  tiled : B.weak = true → c.gear.tiled = true
  roll : B.weak = true → UniformZ (c.h + d.h) (Function.uncurry B.roll)
  rolled : B.weak = true → ∀ e v,
    Rolled c.gear.cap c.short d.short e (c.half e v) (d.half i v) (B.roll v)
  holds : B.weak = true → ∀ v, Holds c.short (fun e => c.half e v) (d.half i v)

/-- A simple stamp: arc even of tile coordinate. -/
def glaze (c : Costume K) : Spark.Stamps :=
  fun e a => Arc a ∧ Arc (fun u => (c.half e u).fringe.tile (a u).1)

/-- Pose check with this stamp, even for any path,
for bandwidth zero. -/
def Sparkles (c d : Costume K) (i : Bool) (B : Spark.Bond K) : Prop :=
  ∀ v x, Spark.Synced 0 (c.pull v) (d.pull v) i (B.pull v) x
    (glaze (c.pull v)) (glaze (d.pull v))

def EitherRole (r s r₀ s₀ : Role) : Prop := (r = r₀ ∧ s = s₀) ∨ (r = s₀ ∧ s = r₀)

/-- Echo and bandwidth-zero requirements besides
the snapshot pairing criterion. Wall-pole interactions are
special; see `Prism`. -/
structure Take.Duet (a b : Take) (t : Toll) (i : Bool) (B : Spark.Bond K) : Prop where
  pledge : Pledge (a.costume t) (b.costume t) i B
  concord : B.weak = true → a.Concord b i B.roll
  sparkles : 6 ≤ a.role.rank → 6 ≤ b.role.rank →
    ¬ EitherRole a.role b.role .wall .pole → t.cap = 0 →
      Sparkles (a.costume t) (b.costume t) i B

/-- For a pair within the same layer. The bond is
fixed even for a repricing meeting `Pays`. -/
def Role.Duets (r : Role) : Prop :=
  ∀ ⦃p : Province⦄ ⦃g : Ensemble⦄, p.OK → g.OK p →
    ∀ ⦃d a d' b t⦄, Versus g d a d' b → a.role = r → b.role = r →
      a.At (g.day d) t → b.At (g.day d') t →
        ∀ i : Bool, ∃ B, ∀ ⦃t'⦄,
          a.Pays (g.day d) t' → b.Pays (g.day d') t' → a.Duet b t' i B

/-- For two different layers; strong clearance. -/
def Role.Mixed (r s : Role) : Prop :=
  ∀ ⦃p : Province⦄ ⦃g : Ensemble⦄, p.OK → g.OK p →
    ∀ ⦃d a d' b t⦄, Versus g d a d' b → EitherRole a.role b.role r s →
      a.Pays (g.day d) t → b.Pays (g.day d') t →
        ∀ i, a.Duet b t i .clear

/-- Bandwidth-zero pose check for such stamped
lifts, even for any path. -/
def Splendid (c : Costume K) : Prop :=
  ∀ v x e,
    let d := c.pull v
    ∀ ⦃a⦄, Spark.Place d.gear d.short (d.half e) x (glaze d e) a →
      Spark.Cut 0 d.short (d.half e) a

/-- Compatibility with lighter crop. -/
def Take.Surveyed (a : Take) (v : K) : Prop :=
  let b := {a with crop := .lite}
  ((∀ e, a.half e v = b.half e v) ∧ a.band v = b.band v) ∨
  ∃ U : Set K4, (∀ x, 1e-7 * a.b.slip.dial.W ≤ a.b.hall.level x → x ∈ U) ∧
    a.Overlap b v v U

/-- Coarse bounds on where the packet is used.
In particular, most layer pairs have disjoint regions. -/
def Role.region (r : Role) (a : Hall K) (x : K4) : Prop :=
  let near := a.level x ≤ 2 * a.d ^ s 612
  let R := a.R x
  let pole := 2.95 ≤ |x 3|
  match r with
  | .rim => R ≤ 0.006
  | .fly => near
  | .arc => ¬near ∧ R ≤ 0.06
  | .bridge | .mate => ¬near ∧ 0.006 < R ∧ ¬pole
  | .wall => ¬near ∧ 0.06 < R
  | .pole => ¬near ∧ 0.06 < R ∧ pole

structure Take.Places (a : Take) (x : K4) : Prop where
  region : a.role.region a.b.hall x
  level : 0 ≤ a.b.hall.level x
  off : a.b.hall.off x ≤ 0
  rim : a.role = .rim → a.b.slip.dial.Hdiam / 1000 ≤ a.b.hall.level x ∧
    ∃ q : K4, a.b.hall.ann.Wide (q 2) ∧ a.b.hall.ann.chart q = x ∧
      ∃ i, |q 3 - a.b.hall.ann.center i| ≤ a.b.hall.ann.door / 4

/-- Single-cell requirements here. In particular:
layer location at haze encounters. -/
structure Take.RoleAt (a : Take) (t : Toll) : Prop where
  surveyed : a.crop = .full → ∀ v, a.Surveyed v
  places (e v c) : Bright ((a.half e v).haze a.short c) → a.Places ((a.half e v).win.pos c)
  clad : a.role.rank ≤ 4 → ∀ v, a.Clad t v
  splendid : 6 ≤ a.role.rank → t.cap = 0 → Splendid (a.costume t)

def Role.Years (r : Role) : Prop :=
  ∀ ⦃p : Province⦄ ⦃s : Stagebill⦄, p.OK → s.OK p →
    ∀ ⦃a : Take⦄ ⦃t⦄, a.role = r → a.At s t → a.RoleAt t

end

class Era : Prop where
  years [AlmanacTables] [Zoom] [Desk] [Calendar] (r : Role) : r.Years
  duets [AlmanacTables] [Zoom] [Desk] [Calendar] {r : Role} :
    r ≠ .fly → r.Duets
  mixed [AlmanacTables] [Zoom] [Desk] [Calendar] {r s : Role} :
    r ≠ s → r.Mixed s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
