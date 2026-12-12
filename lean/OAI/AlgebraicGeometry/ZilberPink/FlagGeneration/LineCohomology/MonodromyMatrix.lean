module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.MarkedLoops

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Test matrices on a ride
-/
open Matrix
open _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B}
variable {C : Cart G} {n : Type} [Fintype n] [DecidableEq n]
namespace Line
variable (L : Line G n)

def axle (r : C.MarkedLoop) := LoopEquations.matrix G (fun i => (L.L.shift _ _ (r.arrive i)).val)

def wheel (r : C.MarkedLoop) := L.test r.arrive

lemma axle_const {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {R : X → C.MarkedLoop} (h : Cart.ContinuousLifts R) (x y : X) :
    L.axle (R x) = L.axle (R y) :=
  congrArg (LoopEquations.matrix G) (funext fun i => congrArg Units.val
    (L.L.shift_eq ⟨_,h.stop none 0⟩ ⟨_,h.stop i 1⟩ (fun a => (R a).arrive i) x y))

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

abbrev track (r : C.MarkedLoop) := r.loopLift h.choice

lemma track_z (r : C.MarkedLoop) (i t) :
    (h.lens (r.point M)).z (h.track r i t) = C.z r.v.2 i t :=
  congrFun (r.map i t) none

lemma starts_unit {r : C.MarkedLoop} (m : C.Starts r.v) : IsUnit (L.wheel r) := by
  obtain ⟨x,p,q,g⟩ := m _ (r.stop_point h.choice)
  let V := h.lens (r.point M)
  have k (i t) : V.proj (h.track r i t) = p i t :=
    Subtype.ext ((h.track_z r i t).trans (q i t))
  have e := (k none 0).trans (p none).source
  let s : Curves.Pfiber V.proj x := ⟨_,e⟩
  refine (h.existsLoopCorrection g s (fun i => h.track r i 1) (fun i => ?_) r.arrive).1
  have l : h.track r i =
      V.covering.liftPath (p i) s ((p i).source.trans e.symm) :=
    (V.covering.eq_liftPath_iff' _).mpr ⟨funext (k i),Subtype.ext (r.start i)⟩
  exact DFunLike.congr_fun l.symm 1

lemma wheel_unit {r : C.MarkedLoop} (m : C.AdmissibleLoops r.v) : IsUnit (L.wheel r) := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc _ _).isPathConnected (Set.nonempty_Icc.mpr zero_le_one))
  obtain ⟨R,t,e,s⟩ := r.camp m
  have w : L.wheel (R 0) = L.wheel (R 1) :=
    congrArg (fun a => Matrix.map a (algebraMap ℚ ℂ)) (L.axle_const t 0 1)
  rw [← e,w]; exact h.starts_unit s
