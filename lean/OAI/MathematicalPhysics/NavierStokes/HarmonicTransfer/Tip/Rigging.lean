module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Theory
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Definition
public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.CtrlDefs


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip
open Analysis.AsymptoticField

/-!
## Seam and entrance conditions for the turn stretches

We require marker conditions on entrance data but don't have to propagate
these through the internal fixed points. They help interpreting the raw fields,
e.g., to get stress generation as prescribed. On entrance we also initialize
extra labels, for later use in controlling ambient stability.
-/

variable [Scale]

/-- Buffer identities on passive tracers. -/
structure Tag.Marker (t : Tag) : Prop where
  force : t.a ≠ 0 → t.g = 1
  buffer : t.g ≠ 0 → t.A = 1

namespace Data

def ω (d : Data) (x : AsymptoticVector3) : AsymptoticVector3 := d.b x • O2.spin x

/-- Reading physical fields (on an O(2)-symmetric slice). -/
def raw (d : Data) : Raw :=
  fun x => (d.ω x, (d.tag x).g • O2.spin x, (d.tag x).a)

def Plot (d : 𝓡 → Data) : Prop :=
  ∀ x, Disc fun z => d z x

def Marker (d : Data) : Prop :=
  ∀ x, (d.tag x).Marker

def Guard (d : Data) : Prop :=
  ∀ x, ‖(d.tag x).g‖ ≤ 1

variable [Params]

/-- Conditions also guaranteed at the exit, independent of the particular choice of
extra labels at entrance. -/
structure Ready (s : Shape) (d : Data) : Prop where
  splits : d.Splits s
  marker : d.Marker
  guard : d.Guard

end Data

/-- Seam datum plus stress. -/
structure Input where
  state : Data
  stress : 𝓡

namespace Input

structure Plot (u : 𝓡 → Input) : Prop where
  state : Data.Plot (fun z => (u z).state)
  stress : Disc (fun z => (u z).stress)

variable [Params]

structure Valid (s : Shape) (u : Input) : Prop where
  ready : u.state.Ready s
  buffer : ∀ x, u.state.b x ≠ 0 → (u.state.tag x).A = 1
  label : ∀ x, (u.state.tag x).X = (u.state.tag x).A • x
  stress : ‖u.stress‖ ≤ de (-100000)

end Input

/-!
## Result of the trim solve

With admissible entrance state given we can choose trim programming
(`tune`). The tip evolution is solved and output suitable for winding
is obtained (`send`) on the tuned domain `runs`; this domain also allows
tiny variations with trim frozen, e.g. varying the stress.
-/

section
variable [Params]

/-- Tuned command and actual transmission to winding. -/
class Rigging where
  tune : Input → Ctrl
  runs : Input → Ctrl → Prop
  send : Input → Ctrl → Data

export Rigging (tune runs send)

/-- License: tune on demand; can freeze command nearby; get outgoing seam data. -/
class Tuned [FeedPlan] [Layout] [Pattern] [Rigging] : Prop where
  runs_valid : ∀ ⦃u c⦄, runs u c → u.Valid entrance
  runs_good : ∀ ⦃u c⦄, runs u c → c.Good
  tune_tiny : ∀ ⦃u : Input⦄, u.Valid entrance →
    ((ds (-0.005))⁻¹ • tune u).Good
  tune_disc : ∀ ⦃u⦄, Input.Plot u →
    (∀ z, ‖z‖ < 1 → (u z).Valid entrance) → Disc (tune ∘ u)
  runs_tune : ∀ ⦃u : Input⦄, u.Valid entrance → runs u (tune u)
  runs_frozen : ∀ ⦃u⦄, Input.Plot u →
    (∀ z, ‖z‖ < 1 → (u z).Valid entrance) →
    ∀ z, ‖z‖ ≤ de (-400) → runs (u z) (tune (u 0))
  send_splits : ∀ ⦃u c⦄, runs u c → (send u c).Splits exit
  send_guard : ∀ ⦃u c⦄, runs u c → (send u c).Guard
  send_plot : ∀ ⦃u c⦄, Input.Plot u → Disc c →
    (∀ z, ‖z‖ < 1 → runs (u z) (c z)) →
    Data.Plot (fun z => send (u z) (c z))

/-- The remaining buffer condition (doesn't have to be propagated in Tip fixed points). -/
class Marked [Rigging] : Prop where
  send_marker : ∀ ⦃u c⦄, runs u c → (send u c).Marker

theorem send_ready [FeedPlan] [Layout] [Pattern] [Rigging] [Tuned] [Marked]
    {u : Input} {c : Ctrl} (h : runs u c) : (send u c).Ready exit :=
  ⟨Tuned.send_splits h, Marked.send_marker h, Tuned.send_guard h⟩

end

/-!
## Posing the early-layer solves over a stress range

For matching in Paper II, given restored data at the seam with
folding, we have to solve the Tip and RT stages. Their internal
solves are largely for single-stress data. This wrapper records
the entire entering family that is to be used. Thus layers, even
for just one stage of motion, can be read out as functions of both
time and stress. Recall these solves proceed backwards chronologically.

No cut-out proxy fields or feedback variables need to be visible
inside these solves.
-/

variable [p : Params]

/-- Stress radius at entry to Tip and RT stages (full range not
necessarily available at all later stages). -/
abbrev seasonRadius : ℝ := Real.exp (-p.B 261)

/-- Input data to solve the early layers, including trim command
settled on after tuning. -/
structure Season where
  input : 𝓡 → Input
  trim : Ctrl

namespace Season

/-- Disc family of early-layer inputs. -/
structure Plot (s : 𝓡 → Season) : Prop where
  input {σ} : Disc σ → (∀ z, ‖z‖ < 1 → ‖σ z‖ ≤ seasonRadius) →
    Input.Plot (fun z => (s z).input (σ z))
  trim : Disc (fun z => (s z).trim)

variable [Rigging]

structure Valid (s : Season) : Prop where
  run : ∀ σ, ‖σ‖ ≤ seasonRadius → runs (s.input σ) s.trim
  stress : ∀ σ, ‖σ‖ ≤ seasonRadius → (s.input σ).stress = σ
  plot : Plot (fun _ => s)

/-- Data for continuing at the seam with winding. -/
abbrev output (s : Season) (σ : 𝓡) := send (s.input σ) s.trim

end Season

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
