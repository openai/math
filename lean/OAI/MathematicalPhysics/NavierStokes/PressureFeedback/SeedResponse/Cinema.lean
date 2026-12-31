module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponseStudio
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Voyage


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.SeedResponse

open Analysis.AsymptoticField Relay NonlinearStack DifferentialLayer SymbolAlgebra Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Wave data to be used across workspaces. -/
structure Cinema extends Tape Index where
  film : Venue Index → Stage
  signal : AsymptoticVector3 → Flight.Signal Index 16
  price : ℝ

variable [Params]

/-- Seed scale in chamber units. -/
def scale : 𝓡 := cpowN (FirstVariation.logSeed pitch)

/-- Seed velocity, used in the close agreement with actual motion. -/
def Tape.velocity {w : World Index}
    (r : Tape Index) (s : Score w 16) (f : Flight w 16) : DifferentialLayer.Vec w.Sym :=
  scale • (Cell.fromLag (s.cell last) (f.F last.castSucc) (f.v last) (r.nominal w)).1

/-- Vertical component of the imposed pulse, before wavelength. -/
def Tape.spark (r : Tape Index) (q : Venue Index) : 𝓡 :=
  let m := r.pulseM (r.base q) 0 (q.2 r.Y)
  scale * Modes.harmonic 1 (q.2 r.X) m

/-- Quantity registered by sensing on a line. -/
def Cinema.listen (r : Cinema) (g : Deck) (q : Venue Index) (M : 𝓡 → AsymptoticMatrix3) : 𝓡 :=
  r.actuator q + r.minus q *
    Stroke.pair g.start g.stop M ((r.film q).color (r.duo q).minus)

section
variable (g : Deck)

/-- Label restriction, not restricting angles. -/
def labels (X : Set AsymptoticVector3) := X ×ˢ (univ : Set Ang)

/-- Blank line. -/
def Ray.Blank (U : Set 𝓡) (v : Ray) : Prop :=
  v.m = 0 ∧ ∀ t ∈ U, v.z t = 0 ∧ v.f t = 0 ∧ v.clip t = 0

/-- Ready also to use through a larger workspace, readers on lanes only.
Off lanes, blank rays ensure that on cutting over the data
we can actually use these very same families there too. -/
structure Tape.Mobile (r : Tape Index) (w : World Index) : Prop where
  X : r.X = probe
  Y : r.Y = 17
  live : r.live ∩ labels g.W ⊆ labels g.lanes
  off (q) : q.1 ∈ g.W → r.base q = q → q ∉ r.live →
    r.plus q = 0 ∧ r.minus q = 0 ∧ r.actuator q = 0
  ink : r.Ink w
  blank (q) : q.1 ∈ g.W \ g.lanes → r.base q = q →
    (r.duo q).plus.Blank w.U ∧ (r.duo q).minus.Blank w.U ∧ (r.duo q).amp = 0
  probe : 1 ≤ ‖w.da r.X‖

end

namespace Cinema
variable (r : Cinema) (e : Ship) (g : Deck)

/-- Lines in use. -/
def liveBase : Set (Venue Index) := {q | q.1 ∈ g.lanes ∧ r.base q = q ∧ q ∈ r.live}

/-- Studio for the selected workspace. -/
def studio (w : World Index) : Studio w 16 where
  toTape := r.toTape
  film := r.film
  lanes := g.lanes
  stop := g.stop
  rise := e.boost w
  price := r.price
  k := pitch
  signal := r.signal

/-- Signal readout at the root. -/
def ring (x : AsymptoticVector3) (M : 𝓡 → AsymptoticMatrix3) (t : 𝓡) : AsymptoticMatrix3 :=
  Masks.mean (r.signal x).window • (r.signal x).play g.start g.stop 0 M t

/-- Match of prescribed signal to a call. -/
structure Writes (c : Call) : Prop where
  price : r.price ≤ c.price
  spark (q) : q.1 ∈ g.W → ∀ t ∈ g.span,
    c.pulse (t, q) = (FinalInsertion.Master.ell last.castSucc * r.spark q) • asymptoticUnitVec 2
  stress (M S : Tx → AsymptoticMatrix3) : (∀ x ∈ g.W, ∀ t ∈ g.span,
    S (t, x) = r.ring g x (fun u => M (u, x)) t) → c.law M S

variable {w' : World Index} (s' : Score w' 16) (f' : Flight w' 16)

/-- Ready waves and seat geometry on the chamber. -/
structure Shines : Prop extends mobile : r.toTape.Mobile g w' where
  looks (q) : q ∈ r.liveBase g → ∀ t ∈ w'.U, ∀ y,
    let u := r.place q 0 y
    (r.studio e g w').Looks s' f' q t y u (r.film q).tri
      (w'.pathM u (f'.F last.castSucc).1 t)
  waves (q) : q ∈ r.liveBase g →
    (r.duo q).Pair (r.film q) w'.U w'.start (fun t => e.rise t q.1) Studio.cost
  amps (q) : q ∈ r.liveBase g →
    ‖r.plus q‖ ≤ Studio.cost ∧ ‖r.minus q‖ ≤ Studio.cost ∧
    ‖r.actuator q‖ ≤ Studio.cost * r.price

/-- Match to the signal prescription on lanes; off lanes, turn the signal off. -/
structure Print : Prop where
  sends (x) : x ∈ g.lanes → f'.Sends g.stop x (r.signal x)
  paints (u : Venue Index) : u.1 ∈ g.lanes →
    let q := r.base u
    let c := r.signal u.1
    ∀ M, NearlyInternalOn M g.span → (∀ t ∈ g.span, (M t).trace = 0) →
      ∀ t ∈ w'.U, (r.plus q * r.listen g q M) • (r.film q).color (r.duo q).plus t =
        c.window u.2 • c.play g.start g.stop last M t
  gate (u : Venue Index) : u.1 ∈ g.lanes → ∀ i a, u ∈ s'.gate i a →
    (r.signal u.1).window (u.2 + a) = (r.signal u.1).window u.2
  off (x) : x ∈ g.W \ g.lanes →
    (r.signal x).window = 0 ∧ (r.signal x).listen = 0 ∧ (r.signal x).paint = 0

/-- Calibrated solution for ink on a larger board than the chamber.
The inputs for calibration are still on the chamber as to geometry
and stroke data; in particular one works on the same `film`, through
the length of the requested board. -/
def Fits (b : ℝ) : Prop :=
  ∀ (w : World Index) (s : Score w 16) (f), Cast e g b g.stop s' f' s f →
    ∀ src, r.Inks w src → r.EmptyAt w src →
      ∃ z, r.InkFix w z ∧ ∀ q ∈ r.liveBase g,
        (z q).Works (r.film q) w.U w'.start (r.duo q) (src q) Studio.cost ∧
        ∀ M, RegularOn M w.U → (∀ t ∈ w.U, (M t).trace = 0) →
          (z q).Calibrated (r.film q) w.U w'.start g.stop (r.duo q) (src q)
            M ((r.studio e g w').dG f' q M) Studio.cost

end Cinema

end PressureFeedback.SeedResponse
end

end OAI.MathematicalPhysics.NavierStokes
