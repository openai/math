module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TraceDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PacketScoreEstimates


open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Set
open scoped FastNormed FastVector

/-! ## Bounds for packet arrays

`Seated` is an assumption for applying the arithmetic building blocks
at given centers. In particular we require a bound on the local number of
packets. A `Wire` packages the fields and strengths of the array; `Valid`
measures the fields in register coordinates and strengths relative to
the unit. No lower bound on strength is imposed.
-/

section
variable {ι : Type*}

structure Wire.Valid (p : Cell) (radius bound : ℝ) (w : Wire ι) : Prop where
  packet (i) : IsPacket radius (w.f i)
  sup (i) : SupLe (w.f i) bound
  coeff (b i) : ‖w.ink b i‖ ≤ bound * p.unit

/-- Budget for one group with a bounded number of cuts.
In particular each jump is exponentially small in physical units. -/
def Cell.groupBudget (p : Cell) : Budget where
  amp := p.V ^ (100000 : ℝ)
  rough := p.V ^ (100000 : ℝ)
  gain := p.V ^ (100000 : ℝ)
  err := p.expTail 0.009

/-- Budget for a complete arithmetic gate or restoring operation. -/
def Cell.gateBudget (p : Cell) : Budget where
  amp := p.V ^ (200000 : ℝ)
  rough := p.V ^ (200000 : ℝ)
  gain := Real.exp (p.N ^ (0.001 : ℝ))
  err := p.expTail 0.0088

end

/-! ## Certificates -/

/-- Exterior bound. -/
def Dim (r : Room) (R ε : ℝ) (f : VF) : Prop :=
  ∀ x ∈ perBox r.L, R < ‖x‖ → ‖f x‖ ≤ ε

structure Track.Realizes (p : Cell) (S : MotionSchedule) (e : Env) (R : ℝ) (B : Budget)
    (x y : Bool → VF) (J : Track) : Prop
    extends Track.Good p.toRoom S e B (x false) (y false) J where
  /-- Any passenger starting near the passive ink ends near its output.
  There is no cut in this condition; the entire passenger goes to the
  intended output, up to small error. -/
  rides {z : ℝ → VF} {A : ℝ} :
    Advects p.L e.ν (p.toRoom.velocity S e J) z S.I →
    SupLe (z S.a - x true) A →
    SupLe (z S.b - y true) (B.gain * (B.err + A)) ∧
    ∀ t ∈ S.I, Dim p.toRoom R (B.gain * (B.err + A)) (z t)
  thru : p.lean = true → ∀ t ∈ Ico S.a S.b, p.Thru (J t)

/-- A packet subprogram. The prescription of motions must be
fixed independently of settings, inputs and environment. -/
structure Cable (ι κ : Type) where
  score : MotionSchedule
  record : Env → Wire ι → Track
  out : Env → Wire ι → Wire κ

namespace Cable

variable {ι κ μ : Type}

def seq (M : Cable ι κ) (N : Cable κ μ) : Cable ι μ where
  score := M.score.seq N.score
  record e x := splice M.score.b (M.record e x) (N.record e (M.out e x))
  out e x := N.out e (M.out e x)

/-- Recode at input and output. -/
def wrap {ι' κ' : Type} (M : Cable ι κ) (f : Wire ι' → Wire ι)
    (g : Wire ι' → Wire κ → Wire κ') : Cable ι' κ' where
  score := M.score
  record e x := M.record e (f x)
  out e x := g x (M.out e (f x))

variable [Fintype ι] [Fintype κ]

structure Works (p : Cell) (P : ControlBudget) (R : ℝ) (B : Budget)
    (d : ι → Port) (d' : κ → Port) (D : Wire ι → Prop) (M : Cable ι κ) : Prop where
  performs : M.score.Performs P
  realizes {e x} : Env.Allowed p M.score.I e → D x →
    Track.Realizes p M.score e R B (x.mass p.toRoom d)
      ((M.out e x).mass p.toRoom d') (M.record e x)
  hol {e : ℂ → Env} {x : ℂ → Wire ι} {U : Set ℂ}
    (hU : IsOpen U)
    (he : ∀ z ∈ U, Env.Allowed p M.score.I (e z))
    (hx : ∀ z ∈ U, D (x z))
    (heh : Env.Hol M.score.I e U) (hxh : Wire.Hol x U) :
    Track.Hol M.score.I (fun z => M.record (e z) (x z)) U ∧
    Wire.Hol (fun z => M.out (e z) (x z)) U

def cut (r : Room) (S : MotionSchedule) (d : ι → Port) (d' : κ → Port)
    (parent : κ → ι) (R : ℝ) : Cable ι κ where
  score := S
  record e x := run r S e (x.mass r d false)
  out e x := extractWire r S e (x.packets r d) parent d' R

end Cable

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
