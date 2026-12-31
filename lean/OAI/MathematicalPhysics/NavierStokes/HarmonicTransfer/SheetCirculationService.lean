module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Post
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.State

/-!
# String field on the emitting lanes

Interface from release to cylinder. Given a lane with its physical motion
near that of the wet release, propagate the incoming thread
across emission. This must work for all provisional fields in the cylinder
solver; in particular, they need not satisfy pressure coupling or the motion
equations exactly.

-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

open scoped FastPack

open FiberEquations (Thread)

section

variable [Challenge]

namespace SheetCirculation

/-- Inputs: post to which release is applied, actual motion and area,
incoming thread data. -/
abbrev Request := (Post × Motion) × PhysQ × Thread PhysQ

end SheetCirculation

namespace FastPack

abbrev StringRequest := SheetCirculation.Request
fast_stage StringRequest

end FastPack

namespace SheetCirculation

namespace Request

variable (x : Request)

abbrev post := x.1.1
abbrev motion := x.1.2
abbrev Y := x.2.1
abbrev seed := x.2.2

abbrev rel [Spool] (b : Block) (i : Strip) :=
  Spool.solve b i x.post .wet

end Request

/-- Thread components vanish early. -/
structure Silent (t : Thread PhysQ) : Prop where
  wx : TrigonometricField.Silent t.wx
  wa : TrigonometricField.Silent t.wa
  wq : TrigonometricField.Silent t.wq
  k : TrigonometricField.Silent t.k

abbrev radius := Real.exp 1e36
abbrev near := Real.exp (-1e37)

variable [SceneRule] [Spool]

/-- The provisional area. -/
structure AreaOK (b : Block) (i : Strip) (y : PhysQ) : Prop where
  Y : TrackFit .wide (track b i) y (Real.exp 1e34)
  dz : ‖TrigonometricField.dz y‖ < 1
  da : ‖Motion.da y‖ < 1
  dq : ‖Motion.dq y‖ < 1
  norm : ‖2 * y - 1‖ ≤ Real.exp (-0.20)

/-- Costs required of our transported thread, including support:
in the far zone it's tangent to surfaces of constant speed coordinate. -/
structure ThreadOK (b : Block) (i : Strip) (t : Thread PhysQ) : Prop where
  wx : TrackFit .wide (track b i) t.wx radius
  wa : TrackFit .wide (track b i) t.wa radius
  wq : TrackFit .wide (track b i) t.wq radius
  k : TrackFit .wide (track b i) t.k radius
  pos : ∀ z ∈ physQ.dom, 0 < cre (t.k z)
  far : ∀ z ∈ physQ.dom, ContinuationToEmission.farZ (Frame.z z) → t.wq z = 0

/-- Allowed seam seed and lane data. The seed can be any extension
from early times subject to the indicated component constraints. -/
structure Good (b : Block) (i : Strip) (x : Request) : Prop extends AreaOK b i x.Y where
  box : x.post ∈ Post.box b i
  u : TrackFit .wide (track b i) (x.motion.u - (x.rel b i).u) near
  v : TrackFit .wide (track b i) (x.motion.v - (x.rel b i).v) near
  w : x.motion.w = (x.rel b i).w
  wx : TrackFit .wide (track b i) x.seed.wx near
  wa : TrackFit .wide (track b i) (x.seed.wa - 1) near
  wq : x.seed.wq = 0
  seam : Silent (ContinuationToEmission.threadRes x.motion x.seed x.Y)
  pos : ∀ z ∈ physQ.dom, Early (Frame.t z) → 0 < cre (x.seed.k z)

/-- Exact thread through emission. -/
structure Solution (b : Block) (i : Strip) (x : Request) (t : Thread PhysQ) : Prop
    extends ThreadOK b i t where
  solves : ContinuationToEmission.threadRes x.motion t x.Y = 0
  seam : Silent (t - x.seed)

def box (b : Block) (i : Strip) : Set Request := {x | Good b i x}

/-- Transported thread solver. -/
class Service where
  solve : Block → Strip → Request → Thread PhysQ

/-- Solver is analytic on the request set and produces solutions there. -/
class Law [Service] : Prop where
  rig (b : Block) (i : Strip) : RigOn (Service.solve b i) (box b i)
  good {b i x} : Good b i x → Solution b i x (Service.solve b i x)

end SheetCirculation

end

/-! ## Certificate for the inverse length step

For the transported string `v` we need positivity of physical
length with a controlled reciprocal. We look for a field `k`
("pitch") such that `k²` times squared physical length stays
near one. `Defect` tests this to leading order: the sum of squares
of just two scaled components will do. We also control the third
(speed) component since it too intervenes in physical length,
although lower order there.
-/

namespace SheetCirculation

open Motion (Arrow)

/-- Standard material angle vector, used initializing. -/
def angle : Arrow := ![0, 1, 0]

/-- Pitch here means a reciprocal length estimate
(not a spatial frequency). -/
structure Pitch (t : Track) (k : PhysQ) : Prop where
  fit : TrackFit .wide t k 1
  pos : ∀ x ∈ physQ.dom, 0 < cre (k x)

structure Defect (k : PhysQ) (v : Arrow) : Prop where
  norm (j : Fin 3) : ‖k * v j‖ ≤ 1
  small : ‖(k * v 0)^2 + (k * v 1)^2 - 1‖ < 1

theorem times {x y : PhysQ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 :=
  (um_mul_left hx le_rfl).trans_lt hy

/-- Robust under perturbation (after scaling, if necessary). -/
theorem Defect.change {k : PhysQ} {u v : Arrow} (h : Defect k u)
    (hs : ∀ j, ‖k * v j - k * u j‖ < 1) : Defect k v := by
  have n j := um_stay (h.norm j) (hs j).le
  have d j : ‖(k * v j)^2 - (k * u j)^2‖ < 1 := by
    rw [sq_sub_sq]
    exact times (um_add (n j) (h.norm j)) (hs j)
  exact ⟨n, um_trans_lt (by rw [add_sub_add_comm]; exact um_add_lt (d 0) (d 1)) h.small⟩

end SheetCirculation
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
