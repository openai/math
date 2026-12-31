module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver


open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer

/-! Extra properties of a single cell used when recognizing a run from a
leaf motion. For this application we specialize to flat gauges (one test
gauge suffices). The costs here need not be as sharp as in the sale of
an actuator; one can do recognition at much wider gaps. -/

variable {A : Type}

section
variable [CommRing A] [Algebra ℚ A]

/-- An exactness hypothesis only in the compact aperture P of interest.
Test at a single cell (thus can use a slot-specific homotopy). -/
structure CurlLift (c : DifferentialLayer.Cell A) (u : Gauge A) (P : A → Prop) (p : ℝ) : Prop where
  solve ⦃w r⦄ :
    DifferentialLayer.VPred P w → u.vec.B w r → c.avg ∘ w = 0 → DifferentialLayer.curl c.d w = 0 →
    ∃ a, P a ∧ u.B a (r + p) ∧ c.avg a = 0 ∧ DifferentialLayer.grad c.d a = w

/-- Frozen residual controls state difference on the compact aperture.
In the application (F,m,X) are frozen data at this cell (so X solves
exactly). The test uses the simple `u.state` rather than a split residual
gauge. -/
structure Detects (c : DifferentialLayer.Cell A) (u : Gauge A) (P : A → Prop)
    (F : DifferentialLayer.Defo A) (m : DifferentialLayer.Vec A)
      (X : DifferentialLayer.State A) (p : ℝ) : Prop where
  recognize ⦃Y k⦄ :
    2 * p ≤ k → DifferentialLayer.SPred P Y → (∃ r, u.state.B Y r) →
    u.state.B (c.fRes F 0 m Y) (-k) → u.state.B (Y - X) (-k + p)

end

/-! ## Factoring a leaf motion

All node positions are in whole-stack units (Cartesian labels, baseline
depth normalized). Inputs:

* A flat stock, cell hypotheses at 10 p, exactness on compact apertures.
* Given launch sources and prescribed increments through slots; the
  baseline launch needn't be compact.
* A leaf motion solving volume and momentum, with **velocity** oscillations
  priced in slot wavelength units. No decomposition of its phases required.
* Room for losses within each slot; no accumulation across slots.

Output: a root motion and an exact run, yielding the leaf trajectory
(on every phase). Estimates here are coarse, notably *no comparison with
a frozen frame*; we will apply finer recognition separately from peeling.

Application in RP: reenter the P stack, with E phases evaluated, on a
deep strip.
-/

namespace Peel

variable {J : ℕ}
variable [Scale] [NormedCommRing A] [Algebra ℚ A]

/-- Launch inputs on the stack. -/
structure Issued (s : DifferentialLayer.Stack A J) (u : Gauge A) (p : ℝ)
    (r : Node J → DifferentialLayer.Vec A) (m : Slot J → DifferentialLayer.Vec A) : Prop where
  pref (j) : DifferentialLayer.VPred (s.pref j) (r j)
  static (j) : s.dt ∘ r j = 0
  incr (i) : r i.succ = r i.castSucc + s.ell i.castSucc • m i
  compact (i) : DifferentialLayer.VPred (s.compactAt i.succ) (m i)
  silent (i) : s.dt ∘ m i = 0
  mean (i) : (s.cell i).avg ∘ m i = 0
  cost (i) : u.vec.B (m i) p

/-- Leaf solves stack-level equations unstressed. -/
structure Leaf (s : DifferentialLayer.Stack A J) (u : Gauge A) (p : ℝ)
    (r : Node J → DifferentialLayer.Vec A) (L : DifferentialLayer.Vec A) : Prop where
  pref : DifferentialLayer.VPred (s.pref (Fin.last _)) L
  init : DifferentialLayer.VPred (s.pref 0) (s.init ∘ L)
  vol : (DifferentialLayer.jacobian s.dx L).det = 1
  mom : s.Momentum L 0 (r (Fin.last _))
  cost : u.defo.B (s.deform L) p
  osc (i) :
    u.vec.B ((s.cell i).osc ∘ (s.ei i.castSucc • s.velocity L)) p
  core (i) :
    DifferentialLayer.VPred s.core ((s.cell i).osc ∘ (s.ei i.castSucc • s.velocity L))

/-- Extraction from L of root motion Y and run z. -/
structure Origin (s : DifferentialLayer.Stack A J) (u : Gauge A) (g : ℝ)
    (r : Node J → DifferentialLayer.Vec A) (m : Slot J → DifferentialLayer.Vec A)
    (L Y : DifferentialLayer.Vec A) (z : DifferentialLayer.Run A J) :
      Prop extends Done s (Fin.last _) z where
  region : s.Region z
  m_eq : z.m = m
  X_fee (i) : u.state.B (z.X i) g
  S_fee (j) : u.mat3.B (z.S j) g
  pref : DifferentialLayer.VPred (s.pref 0) Y
  deform : s.deform Y = z.F 0
  init : s.init ∘ Y = s.init ∘ L
  vol : (DifferentialLayer.jacobian s.dx Y).det = 1
  mom : s.Momentum Y (s.stress z 0) (r 0)
  cost : u.vec.B (s.ei 0 • (s.velocity Y - s.velocity L)) g
  core : DifferentialLayer.VPred s.core (Y - L)
  leaf_deform : s.deform L = z.F (Fin.last _)
  restore : s.traj z Y (Fin.last _) = L

variable [IsUltrametricDist A] [NormedAlgebra 𝓡 A]

/-- Flat gauge hypotheses on a cell. All costs are logarithmic.
Work with cell bounds at 10 p to have room for losses in the update.
The average and the time primitive are nonexpanding. -/
structure Kit (c : DifferentialLayer.Cell A) (u : Gauge A) (p g : ℝ) : Prop
    extends CellLaw (.flat u) c (10 * p) g where
  flat : (Stock.OK (LayerSplice.Stock.flat u))
  positive : 0 < p
  room : tax (10 * p) + 10 * p ≤ g
  primitive ⦃f r⦄ : u.B f r → u.B (c.prim f) r
  avg ⦃f r⦄ : u.B f r → u.B (c.avg f) r

/-- Ambient hypotheses on the stack. One cost p suffices for input
bounds. One coarser cost g suffices for output bounds. We also use g
for the precision set by the wavelength separation. -/
structure Setup (s : DifferentialLayer.Stack A J)
    (u : Gauge A) (p g : ℝ) : Prop extends s.Structure where
  kit (i) : Kit (s.cell i) u p g
  ratio (i) : u.B (s.ratio i) (-g)
  curlLift (i) : CurlLift (s.cell i) u (s.compactAt i.succ) p

/-- Further hypotheses on the frozen data. For recognition we suppose
the coarse cost g equals `t.q`. -/
structure Reset (s : DifferentialLayer.Stack A J)
    (u : Gauge A) (t : Terms J) (b : Batch A J) : Prop where
  fee (i) : t.q ≤ t.p i
  left (i : Slot J) ⦃X⦄ : DifferentialLayer.SPred (s.compactAt i.succ) X →
    (b.seat i).latch (s.cell i) (0, X)
  detects (i : Slot J) : Detects (s.cell i) u (s.compactAt i.succ)
    (b.F i.castSucc) (b.m i) (b.X i) (t.p i)

end Peel

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
