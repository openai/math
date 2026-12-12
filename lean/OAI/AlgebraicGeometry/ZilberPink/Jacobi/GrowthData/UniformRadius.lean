module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData.UniformDisk

/-!
# A broad tent
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

open OAI.NumberTheory.Transcendence Analytic Geo AG Set Filter _root_.Topology

open Groups Pink PurePeriod Matrix
open scoped Plot PointedDomain Matrix.Norms.Operator Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s} {sng : JacobiPresentation s J S B}
  {k : GeometricPeriods B} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

variable (r : Scene E sng k)

def reach (p : r.X.Pt) := (pressure r.X.H p ^ (canopied r).choose)⁻¹

lemma reach_pos (p) : 0 < reach r p := by
  have := pressure_two r.X.H p
  unfold reach
  positivity

lemma reach_cont : Continuous (reach r) :=
  ((pressure_cont _).pow _).inv₀ fun p =>
    pow_ne_zero _ (by have := pressure_two r.X.H p; positivity)

lemma reach_sa {K} : SA K (reach r) := by
  have := pressure_sa r.X.H (k := K)
  unfold reach
  sadef

def room (p) := Metric.ball (pole r p) (reach r p)

lemma room_center (p) : pole r p ∈ room r p := Metric.mem_ball_self (reach_pos ..)

lemma room_pair (p w t) : (w,t) ∈ room r p ↔
    dist w (p ∘ r.w) < reach r p ∧ ‖t‖ < reach r p := by
  simp only [room,pole,Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]

lemma room_clear {p y} (m : y ∈ room r p) : Clear r p y :=
  (canopied r).choose_spec p y m

lemma room_norm {p y} (m : y ∈ room r p) :
    dist (bar r.L.W.H (silk r p y)) (bar r.L.W.H (r.v.pt p)) < 1 := by
  obtain ⟨_,a,b,-⟩ := (room_clear r m).1.2
  exact b.trans_le a

/-- Chart for the broad tent. -/
def roof (p) := r.L.canvas ∘ silk r p

lemma roof_hol {p y} (m : y ∈ room r p) : HolAt (roof r p) y := by
  have h := ((room_clear r m).1.near (iso r _)).1
  have g : HolAt (fun y => (r.v.pt p, tilt k y)) y := regAt_const.prodMk (tilt_hol k y)
  have t : HolAt (silk r p) y := RegAt.comp (x := y) (f := fun y => (r.v.pt p, tilt k y)) (g := fun t => tap (H := r.L.W.H) (pane r) t.1 t.2) h g
  exact (r.L.qc.morph.holAt _).comp t

lemma roof_u (p y) : roof r p y ∈ k.P.U := r.L.mem _

lemma roof_z {p y} (m : y ∈ room r p) :
    k.P.z (roof r p y) = tilt k y :=
  (r.L.z_eq _).symm.trans (room_clear r m).1.1

lemma roof_tent (p) : k.Tent (r.ash p) (p ∘ r.w) (roof r p) := by
  refine ⟨roof_hol r (room_center ..),congrArg _ (silk_pole r p),?_⟩
  exact eventually_of_mem (Metric.isOpen_ball.mem_nhds (room_center r p)) fun y m =>
    ⟨roof_u r p y,(room_clear r m).2,congrFun (roof_z r m)⟩

-- As in Tent.fly
lemma roof_in {p y} (m : y ∈ room r p) (hy : y.2 ≠ 0) :
    roof r p y ∈ range k.C.u := by
  apply (self_of_znhds (k.P.chart (roof_u r p y)).mem).mpr
  rw [roof_z r m]
  exact fun i h => mul_ne_zero (pow_ne_zero _ hy) ((room_clear r m).2 i h)
