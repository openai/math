module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Short
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.PassingToBoostedCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.CoupledFeedback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.SolutionsFromReducedData

/-!
# Reading off the cylinder

Two links to the short archive in Paper II A16.

* We augment the cylinder record with incoming potential for gauge
  reconstruction and comparison to the exterior. This intermediate
  step is per *call*: it needn't already have through-field feedback.
* On the middle patch of the returned archive one reads fields of
  the film from the cylinder. The latter uses boosted coordinates,
  with axial coordinate z instead of rail label x, so the density
  picks up a Jacobian and contravariant velocities the usual factors.
  We don't describe all fields here (e.g., pressure).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField FiberEquations
open scoped FastPack FastEnds
variable [Scale]

/-! ## Gauge docket -/

section
open Gauge
variable [Capacity]

class Register where
  docket : Call → Docket

export Register (docket)

abbrev correction [ExRad] [Maker] [Register] (c : Call) := make (docket c)

variable [Register] [Params] [Vacuum]
variable [Tune] [ContinuationToEmission.Prelude] [Layout]
  [FocusingFixedPoint.Solver] [ContinuationToEmission.EmissionFeedback]

class RegisterOK : Prop where
  rig : RigOn docket callSet
  fit {c : Call} : c.OK → (docket c).Fit
  wall (c : Call) (s) : (docket c).wall s = (ContinuationToEmission.EmissionFeedback.state s c).wall
  base (c : Call) (s) : (docket c).base s = ContinuationToEmission.EmissionFeedback.base s c

end

/-! ## In the middle -/

variable [EmissionCurve]

namespace Short

abbrev axial (x : Lane) := x.1.1.1.2
abbrev time (x : Lane) := x.1.1.1.1

variable {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]

theorem up_mem {s : Segment} {x : Lane} (hx : x ∈ s.flimsy.qSlab.dom)
    (ht : time x ∈ τ.dom) : up x ∈ τ.physS.qSlab.dom :=
  ⟨⟨⟨⟨⟨ht, trivial⟩, trivial⟩, trivial⟩, hx.1.2⟩, hx.2⟩

structure Reads {s : Segment} (t : s.Tale) (c : ContinuationToEmission.State τ)
    (b : Block) (i : Strip) (x : Lane) : Prop where
  u : t.film.u b i x = ((c.motion b i).u (up x) - U) / EmissionCurve.g (axial x)
  v : t.film.v b i x = (c.motion b i).v (up x)
  w : t.film.w b i x = (c.motion b i).w (up x)
  m : t.film.m b i x = EmissionCurve.g (axial x) * (c.motion b i).m (up x)
  wx : t.thread.wx b i x = (c.thread b i).wx (up x) / EmissionCurve.g (axial x)
  wa : t.thread.wa b i x = (c.thread b i).wa (up x)
  wq : t.thread.wq b i x = (c.thread b i).wq (up x)
  k : t.thread.k b i x = (c.thread b i).k (up x)

variable
  {σ : Tile 𝓡} [FrameCap (σ.prod zTile)] [CellCap (σ.prod zTile)]
  {s : Segment} {t : s.Tale} {b : Block} {i : Strip} {x : Lane}
  {c : ContinuationToEmission.State τ} {d : ContinuationToEmission.State σ} {S : Set 𝓡}

theorem Reads.sync (h : Reads t d b i x) (hx : x ∈ s.flimsy.qSlab.dom)
    (he : ContinuationToEmission.State.Sync S c d)
    (hc : time x ∈ τ.dom) (hd : time x ∈ σ.dom) (ht : time x ∈ S) :
    Reads t c b i x := by
  have e j := (he.layer j b i _ (up_mem hx hc) (up_mem hx hd) ht).symm
  exact {
    u := h.u.trans (by rw [e .u])
    v := h.v.trans (e .v)
    w := h.w.trans (e .w)
    m := h.m.trans (congrArg (_ * ·) (e .m))
    wx := h.wx.trans (congrArg (· / _) (e .wx))
    wa := h.wa.trans (e .wa)
    wq := h.wq.trans (e .wq)
    k := h.k.trans (e .k)
  }

end Short

variable [Capacity] [Params]
variable [Short] [Harp] [ContinuationToEmission.EmissionFeedback]
variable [ContinuationToEmission.Prelude] [Vacuum] [Layout] [FocusingFixedPoint.Solver] [Tune]

class ShortMid : Prop where
  reads {r : Request} : r.OK → ∀ (s : Segment) b i, ∀ x ∈ s.flimsy.qSlab.dom,
    Mid (Short.axial x) →
    Short.Reads (Short.book s r) (ContinuationToEmission.EmissionFeedback.state s (Harp.call r)) b i x

/-! Read across solution-time seams in the full history. -/

namespace ShortMid
open Short
variable [Meters] [Shade] [ElasticDrive.Demand] [ContinuationToEmission.BridgeOK] [ShortMid] [HarpOK]
variable {r : Request}

theorem early (hr : r.OK) (b i) (x) (hx : x ∈ Segment.full.flimsy.qSlab.dom)
    (hm : Mid (axial x)) (he : Early (time x)) :
    Reads (book .full r) (ContinuationToEmission.EmissionFeedback.state .pre (Harp.call r)) b i x :=
  have ht := hx.1.1.1.1
  (reads hr .full b i x hx hm).sync hx (ContinuationToEmission.BridgeOK.solves _ hr.call).pre
    (Segment.mem_pre ht he) ht he

theorem emission (hr : r.OK) (b i) (x) (hx : x ∈ Segment.full.flimsy.qSlab.dom)
    (hm : Mid (axial x)) (ht : time x ∈ timeTile.dom) :
    Reads (book .full r) (ContinuationToEmission.EmissionFeedback.emission (Harp.call r)) b i x :=
  (reads hr .full b i x hx hm).sync hx (ContinuationToEmission.BridgeOK.solves _ hr.call).emit
    ht hx.1.1.1.1 trivial

end ShortMid
end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
