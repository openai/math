module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Wake
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatesOnPairsOfPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedOnly


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ElasticDrive.Pad

open Analysis.AsymptoticField Packet Set
open scoped FastPack

variable [Scale]

/-- Lane-population weight (q² moment one). -/
def wt [PadPop] : Qpkt := speedPkt qPad

open PadPopBounds in
lemma wt_profile [PadPop] [PadPopBounds] : Profile wt qPad := by
  have h : SpeedFits qPad 1 :=
    ⟨qPad_regular.mono (subset_univ _), fun q _ =>
      ((qPad_cjet q).mono (qPad_le q)).mono_set
        (fun _ hv => le_trans hv (by tfast : ‖B‖⁻¹ ≤ 1))⟩
  exact h.profile

/-! ## Solver specification -/

/-- Displacement in area: negative spin-block tail (`uppY` is the same
for all non-edge blocks including core and spin). -/
def Z (n : Ypk) := -uppY .core n

/-- Resulting area, from the trial mass moment only. -/
def surf [Base] (n : Ypk) : Qpkt := liftQ (Base.axisRef .spin + Z n)

/-- Lane output: normalized axial velocity, normalized angular velocity,
relative density. -/
abbrev Run := Qpkt × Qpkt × Qpkt

namespace Run
variable (r : Run)

abbrev u := r.1
abbrev v := r.2.1
abbrev m := r.2.2

/-- Normalized material derivative. -/
def along (f : Qpkt) := P⁻¹ • dt f + r.u * dz f + r.v * da f

/-- Radial acceleration/radius, normalized by P². -/
def rr (y : Qpkt) :=
  r.along (r.along y) * Ring.inverse (2 * y) -
    (r.along y * Ring.inverse (2 * y)) ^ 2 - r.v ^ 2

structure Motion (y : Qpkt) : Prop where
  axial : r.along r.u = -(r.rr y * dz y)
  angular : r.along (2 * y * r.v) = -(r.rr y * da y)
  cont : P⁻¹ • dt r.m + dz (r.m * r.u) + da (r.m * r.v) = 0

def load [Base] (n : Ypk) := r.m * r.rr (surf n)

structure Good (w : Width) : Prop where
  u : Packet.Good w (r.u - Q)
  v : Packet.Good w r.v
  m : Packet.Good w (r.m - 1)

structure Match (Z : Set 𝓡) (s : Run) : Prop where
  u : Agree (Column Z) r.u s.u
  v : Agree (Column Z) r.v s.v
  m : Agree (Column Z) r.m s.m

end Run

/-- Integrate against speed weight, apply singular vertical primitive,
scale by minus T^(−e)/K, and reduce. -/
def press [PadPop] (load : Qpkt) :=
  (-shadeCoeff) • red (singY (intQ (wt * load)))

/-- Pad domain uses only the mass box, independent of masking. -/
def domain (w : Width) : Set Ypk :=
  {n | ∃ m : Mom, m.Box true w ∧ m.n = n}

abbrev speedSize : ℝ := Real.exp (-0.57)
abbrev massSize : ℝ := Real.exp (-0.289)

/-- Bounds for both variants of direct solve; unmasked (`μ = false`) runs
need additional quiet-exterior and level properties, and the equations. -/
structure DirectRun [Base] (μ : Bool) (w : Width) (n : Ypk) (r : Run) : Prop where
  good : r.Good w
  u : WOver (r.u - Q) tWeight univ (.const speedSize)
  v : WOver r.v tWeight univ (.const speedSize)
  m : WOver (r.m - 1) tWeight univ (.const massSize)
  up (z) (hz : ZLeft ‖B‖ z) :
    WOver r.v tWeight (ZPatch z) (.const (Real.exp (-3.5)))
  noSpin (h : μ = false) : Agree (Column {z | ‖B‖ < ‖z‖}) r.v 0
  motion (h : μ = false) : r.Motion (surf n)
  y_rate (h : μ = false) (hn : n.YRate) : r.u.YRate ∧ r.v.YRate ∧ r.m.YRate

class Solver where
  solve : Bool → Ypk → Run

export Solver (solve)

section
variable [Solver]

/-- The solver meets these bounds; analytic dependence; locality of the
upstream solution, including when switching masking. -/
class SolverLaw [Base] : Prop where
  direct {μ w} (hd : Direct μ w) {n} (hn : n ∈ domain w) :
    DirectRun μ w n (solve μ n)
  rig {μ w} (hd : Direct μ w) : RigOn (solve μ) (domain w)
  front {μ w μ' w'} (hd : Direct μ w) (hd' : Direct μ' w')
    {n n'} (hn : n ∈ domain w) (hn' : n' ∈ domain w')
    (ha : Agree (Column HarmonicTransfer.front) n n') :
      (solve μ n).Match HarmonicTransfer.front (solve μ' n')
  precore {μ w μ' w'} (hd : Direct μ w) (hd' : Direct μ' w')
    {n n'} (hn : n ∈ domain w) (hn' : n' ∈ domain w')
    (ha : Agree (Column HarmonicTransfer.precore) n n') :
      (solve μ n).Match HarmonicTransfer.precore (solve μ' n')

/-- How this solver provides the engine's direct ideal elastic response. -/
class Formula [Base] [PadPop] [Elastic] : Prop where
  response (μ n) : Elastic.response μ n = press ((solve μ n).load n)

end

/-- Estimates needed at the reference to construct the paired solver. -/
class OriginPad [Reference] : Prop where
  mem : (origin.rows .spin).n ∈ domain .narrow
  y_rate : (origin.rows .spin).n.YRate

/-!
## Elastic response with wake

Now we perturb around a narrow input. There can be genuine broad wakes;
we use pair-solving on the lanes too. The arbitrary broad perturbation is
very small compared to the changes allowed in the narrow component.

Here the normalized pressure load need only be crudely controlled. We
obtain better estimates by shrinking the domain.
-/

variable [Challenge]

def spinRow (r : Duo Rows) : Duo Ypk := fun w => (r w .spin).n

/-- Domain for paired solve (before shrinking). -/
def ample [Reference] : Set (Duo Ypk) :=
  {n ∈ duoSet domain |
   ∀ w, WOver (n w - (origin.rows .spin).n) tWeight univ (.const (Real.exp (-300)))}

class Paired where
  solveFull : Duo Ypk → Duo Run

export Paired (solveFull)

variable [Solver] [Paired]

/-- Solves equations through the wake (both worlds). Load bounded;
matches direct solve up front, and fully for dry. No split for equal input. -/
structure FullRun [Base] (n : Duo Ypk) (r : Duo Run) : Prop where
  good (w) : (r w).Good w.width
  motion (w) : (r w).Motion (surf (n w))
  load : DWOver (fun w => (r w).load (n w)) tWeight univ (.const (Real.exp 100))
  front (w) : (r w).Match HarmonicTransfer.front (solve true (n w))
  dry : r .dry = solve false (n .dry)
  pure : n .dry = n .wet → r .dry = r .wet

class PairedLaw [Base] [Reference] : Prop where
  full {n} (hn : n ∈ ample) : FullRun n (solveFull n)
  rig : RigOn solveFull ample

/-- Engine's whole (paired) ideal elastic response via this solver. -/
class FullFormula [Base] [PadPop] [Reference] [ElasticOp] : Prop where
  ample_of {r} (hr : r ∈ elasticDomain) : spinRow r ∈ ample
  elastic (r w) :
    ElasticOp.elastic r w = press ((solveFull (spinRow r) w).load (r w .spin).n)

end HarmonicTransfer.ElasticDrive.Pad

end

end OAI.MathematicalPhysics.NavierStokes
