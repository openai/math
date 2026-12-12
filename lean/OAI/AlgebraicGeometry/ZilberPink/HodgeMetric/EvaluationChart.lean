module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Slice
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.NearbyMarking
public import OAI.Analysis.MatrixDerivatives
public import OAI.Analysis.MatrixCalculus

/-!
# Coordinate evaluation on Plaines
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open scoped _root_.Topology
open MatrixAnalytic

def room (P : Plain E ι) (x : ι → ℂ) : P.H.Pt :=
  Classical.epsilon fun z => P.coord z = x

def scene (P : Plain E ι) (g : Matrix n n P.A) (x : ι → ℂ) : Matrix n n ℂ :=
  g.map (room P x)

lemma room_coord (P : Plain E ι) {x} (hx : x ∈ P.good) :
    P.coord (room P x) = x :=
  Classical.epsilon_spec (show ∃ z, P.coord z = x from ⟨_, P.coord_point _ hx⟩)

lemma room_eq (P : Plain E ι) {x z} (e : P.coord z = x) : room P x = z := by
  subst x
  exact P.injective_coord (room_coord _ (P.good_coord z))

lemma analytic_room (P : Plain E ι) {x} (hx : x ∈ P.good) (a : P.A) :
    AnalyticAt ℂ (fun t => room P t a) x :=
  P.analyticAt (fun i =>
    ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).congr
      (by filter_upwards [P.isOpen_good.mem_nhds hx] with t ht using
        congrFun (room_coord _ ht).symm i)) _

omit [DecidableEq n] in
lemma analytic_scene (P : Plain E ι) {x} (hx : x ∈ P.good)
    (g : Matrix n n P.A) : AnalyticAt ℂ (scene P g) x :=
  analyticAt_matrix_iff.mpr fun i j => analytic_room P hx (g i j)

omit [DecidableEq n] [Fintype n] in
lemma scene_eq (P : Plain E ι) (g : Matrix n n P.A) {x z} (e : P.coord z = x) :
    scene P g x = g.map z := by
  rw [scene, room_eq _ e]

lemma analytic_splice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : X → (ι → ℂ)} {w : X → ℂ} {x}
    (hu : AnalyticAt ℂ u x) (hw : AnalyticAt ℂ w x) :
    AnalyticAt ℂ (fun t => splice (u t) (w t)) x := by
  apply analyticAt_pi_iff.mpr
  rintro (_|i)
  · exact hw
  · exact analyticAt_pi_iff.mp hu i

/-- Face and transverse coordinate. -/
def near (B : BoundaryPair E ι) (y : B.D.Mark) (z : ℂ) :=
  splice (center B y) z

/-- Matrix of regular functions evaluated at a face
point, with transverse coordinate. -/
def view (B : BoundaryPair E ι) (g : Matrix n n B.A) (y : B.D.Mark) (z : ℂ) :=
  scene B.toPlain g (near B y z)

omit [DecidableEq n] in
lemma analytic_view (b : NearbyMark B) (g : Matrix n n B.A)
    (y : B.D.Mark) {z} (hz : ‖z‖ ≤ 2*b.rad y) :
    AnalyticAt ℂ (view B g y) z :=
  (analytic_scene _ (b.small _ _ hz).1 g).comp (f := near B y)
    (analytic_splice analyticAt_const analyticAt_id)

lemma near_zero (B : BoundaryPair E ι) (y : B.D.Mark) :
    B.coord (B.base.pt (B.D.loc y)) = near B y 0 :=
  B.coord_base _

lemma NearbyMark.near_q (b : NearbyMark B) (y τ) (h : ‖Puiseux.q τ‖ ≤ 2*b.rad y) :
    B.coord (B.loc.pt (B.U.loc (b.seat y τ))) = near B y (Puiseux.q τ) :=
  (B.coord_loc _).trans (b.coord _ _ h)

omit [DecidableEq n] [Fintype n] in
lemma view_zero (B : BoundaryPair E ι) (g : Matrix n n B.A) (y : B.D.Mark) :
    view B g y 0 = g.map (B.base.pt (B.D.loc y)) :=
  scene_eq _ _ (near_zero _ _)

omit [DecidableEq n] [Fintype n] in
lemma NearbyMark.view_q (b : NearbyMark B) (g : Matrix n n B.A) (y τ) (h : ‖Puiseux.q τ‖ ≤ 2*b.rad y) :
    view B g y (Puiseux.q τ) = g.map (B.loc.pt (B.U.loc (b.seat y τ))) :=
  scene_eq _ _ (b.near_q _ _ h)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
