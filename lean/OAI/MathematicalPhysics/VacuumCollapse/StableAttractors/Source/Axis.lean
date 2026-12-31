module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe

/-!
# Axial system for [V] F3.1

Rate operators of the aligned waves on the axis, and the effective
rate operators in units of the leading shell amplitude.

* `E`: reduced linearized wave; `C`: constraint; `X`: gauge.
* `lorenz` and `gauge`: symbols from E to C and from X to E.
* `project`: normalized TT readout.

See `Flux` for transport identities, `Secure` for estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl ER Filter Topology Set

def indicialL {ι : Type} [Fintype ι] [DecidableEq ι] (v : Rates) (a : Wave.Coeff ι) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap ((Matrix.of (indicial v a)).mulVecLin)

namespace Conductor

variable {c : Config}

def frame (r : Conductor c) (t : ℝ) : Frame c := (r.s t).1
def cov (r : Conductor c) (t : ℝ) : X 4 := (r.frame t).cov (r.metric t)
def density (r : Conductor c) (t : ℝ) : ℝ := (r.frame t).density (r.metric t)
def screen (r : Conductor c) (t : ℝ) : Basis2 ℝ := (r.frame t).screen (r.metric t)
def project (r : Conductor c) (t : ℝ) := (r.frame t).project (r.metric t)
def gauge (r : Conductor c) (t : ℝ) := Raw.symJ (r.metric t) (r.cov t)
def lorenz (r : Conductor c) (t : ℝ) := Raw.symC (invTen (r.metric t)) (r.cov t)

/-- Prescribed log derivative of leading amplitude. -/
def shift (r : Conductor c) (t : ℝ) : ℝ := r.v.κ * m r.v + r.mu t

def axialE (r : Conductor c) (t : ℝ) : Ten ℝ →L[ℝ] Ten ℝ :=
  indicialL r.v (Wave.LinearEq.align (r.f.eWave r.g) r.phi (X.cons t focus))
def shiftedE (r : Conductor c) (t : ℝ) : Ten ℝ →L[ℝ] Ten ℝ :=
  r.axialE t - r.shift t • ContinuousLinearMap.id ℝ _

def axialC (r : Conductor c) (t : ℝ) : X 4 →L[ℝ] X 4 :=
  indicialL r.v (Wave.LinearEq.align (r.f.cWave r.g) r.phi (X.cons t focus))
def shiftedC (r : Conductor c) (t : ℝ) : X 4 →L[ℝ] X 4 :=
  r.axialC t - r.shift t • ContinuousLinearMap.id ℝ _

def axialX (r : Conductor c) (t : ℝ) : X 4 →L[ℝ] X 4 :=
  indicialL r.v (Wave.LinearEq.align (r.f.xWave r.g) r.phi (X.cons t focus))
def shiftedX (r : Conductor c) (t : ℝ) : X 4 →L[ℝ] X 4 :=
  r.axialX t - r.shift t • ContinuousLinearMap.id ℝ _

/-- Axial hypotheses for transport, local in time.
No hypotheses on the voice slots or scalar amplitude. -/
structure Runs (r : Conductor c) (t : ℝ) : Prop where
  usable : Usable ((c.N : ℕ∞)+3) r.f r.g r.v t (r.s t)
  motion : ∀ᶠ u in 𝓝 t,
    HasDerivAt r.frame (frameVel (tensor r.g) r.v u (r.frame u)) u

/-- Pointwise strict damping along the axis. -/
def Damped (r : Conductor c) (n : X 4 → Norms) (t : ℝ) : Prop :=
  r.f.Damped r.g n (r.event t) ∧ CAt 1 n (r.event t)

/-- Quantitative conditions at a single point. -/
structure Safety (G : Gauge) (r : ℋ (Conductor c)) (n : ℋ (X 4 → Norms))
    (t : ℋ ℝ) : Prop where
  frame : G.Safe {z | Frame.Valid z} (r.frame t)
  metric : G.Safe {g | Temporal (unpack g)} (r.metric t)
  norms : G.Safe {b : Norms | Mat.PosDef (unpack b.1) ∧ Mat.PosDef (unpack b.2)} (n (r.event t))
  grad : G.Safe univ (grad4 r.g (r.event t))
  aux : G.Safe univ (r.f.a (r.event t))

/-- Conditions for uniform estimates on a time interval. -/
structure Secure (G : Gauge) (r : ℋ (Conductor c)) (n : ℋ (X 4 → Norms))
    (s t : ℋ ℝ) : Prop where
  le : Ev (s ≤ t)
  runs : Ev (∀ u ∈ Icc s t, r.Runs u)
  damped : Ev (∀ u ∈ Icc s t, r.Damped n u)
  safe : ∀ u : ℋ ℝ, Ev (u ∈ Icc s t) → Safety G r n u

end Conductor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
