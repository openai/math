module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitRayCoordinates
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.NormalCoordinate
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedFibers
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# A marked sector at a boundary point

Marking on a logarithmic sector; meridian shift constant.
As SlitMarking/Lap, Puiseux.Sector, Metric.Seat.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
open scoped unitInterval

variable {y : B.D.Mark}

structure MarkedSector (D : CollisionGeometry G) (y : B.D.Mark) where
  r : ℝ
  pos : 0 < r
  μ : ℂ → (LimitFiber D).Mark
  cont : ContinuousOn μ (Puiseux.sector r)
  base {s} (h : s ∈ Puiseux.sector r) : heading D (μ s) = y
  z {s} (h : s ∈ Puiseux.sector r) : offset D (μ s) = Puiseux.q s
  gloss {z} (h : ‖z‖ < r) : ContinuousAt D.cove.offset z

open Filter _root_.Topology

lemma markedSector_exists [CocycleExtension] (g : D.Good) (y : B.D.Mark) :
    Nonempty (MarkedSector D y) := by
  classical
  have h : ∀ᶠ z in 𝓝 (0 : ℂ), D.cove.full.Good (B.D.loc y) z ∧
      ContinuousAt D.cove.offset z := by
    apply Eventually.and
    · exact Polynomial.continuous _ |>.continuousAt |>.eventually_ne (D.cove.zero _)
    · exact D.cove.offset_zero.eventually_analyticAt.mono (fun _ h => h.continuousAt)
  obtain ⟨r,rpos,rh⟩ := Metric.eventually_nhds_iff_ball.mp h
  simp only [Metric.mem_ball,dist_zero_right] at rh
  let f : C(Puiseux.sector r,(LimitFiber D).Pt) := {
    toFun s := D.cove.out.make (B.D.loc y) (Puiseux.q s)
      ((D.cove.good ..).mpr ⟨Puiseux.q_ne _,(rh _ s.prop).1⟩)
    continuous_toFun := D.cove.out.continuous_make continuous_const
      (Puiseux.continuous_q.comp continuous_subtype_val) }
  have fb (s) : D.cove.out.base.pt (f s) = B.D.loc y := by
    simp only [f,ContinuousMap.coe_mk,D.cove.out.make_base]
  have := Puiseux.sector_simplyConnected rpos
  let o := Classical.arbitrary (Puiseux.sector r)
  obtain ⟨x,b,u⟩ := (galleries g).stud rfl y _ (fb o)
  obtain ⟨c,⟨init,cover⟩,_⟩ := (LimitFiber D).covering.existsUnique_continuousMap_lifts f o x u
  let μ : ℂ → (LimitFiber D).Mark := fun s => if h : s ∈ Puiseux.sector r then c ⟨s,h⟩ else x
  refine ⟨⟨r,rpos,μ,?_,?_,?_,fun h => (rh _ h).2⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine c.continuous.congr fun s => ?_
    symm; exact dite_eq_left s.prop
  · intro s h
    unfold μ; rw [dite_eq_left h]
    exact lift_fixed (proj D) isPreconnected_univ c.continuous.continuousOn
      (fun t _ => Eq.trans (congrArg _ (congrFun cover t)) (fb t))
      (Set.mem_univ o) (by rw [init]; exact b) _ trivial
  · intro s h
    unfold μ; rw [dite_eq_left h]
    refine (congrArg (fun p => p D.cove.out.z) (congrFun cover _)).trans ?_
    simp only [f,ContinuousMap.coe_mk,D.cove.out.make_z]

namespace MarkedSector
variable (S : MarkedSector D y) {s : ℂ}

abbrev sector := Puiseux.sector S.r

def start : ℂ := (Puiseux.sector_nonempty S.pos).choose

lemma init : S.start ∈ S.sector := (Puiseux.sector_nonempty S.pos).choose_spec

lemma base_loc (h : s ∈ S.sector) : D.cove.out.base.pt ((LimitFiber D).loc (S.μ s)) = B.D.loc y := by
  rw [← heading_loc,S.base h]

lemma rotate (h : s ∈ S.sector) (t : ℝ) : s + t ∈ S.sector := by
  simpa [sector,Puiseux.mem_sector_iff S.pos] using h

lemma turn (h : s ∈ S.sector) : s+1 ∈ S.sector := by simpa using S.rotate h 1

lemma same (h : s ∈ S.sector) :
    (LimitFiber D).loc (S.μ s) = (LimitFiber D).loc (S.μ (s+1)) := by
  apply D.cove.out.ext_pt
  · rw [S.base_loc h,S.base_loc (S.turn h)]
  · change offset _ _ = offset _ _
    rw [S.z h,S.z (S.turn h),Puiseux.q_add_one]

variable {n : Type} [DecidableEq n] [Fintype n] (V : ArithmeticSystem 2 (LimitFiber D) n)

def wind : GL n ℚ := V.shift _ _ (S.same S.init)

lemma winding (h : s ∈ S.sector) : V.shift _ _ (S.same h) = S.wind V := by
  have := Puiseux.sector_simplyConnected S.pos
  let c : C(Puiseux.sector S.r,(LimitFiber D).Mark) := ⟨_,S.cont.domRestrict⟩
  exact V.shift_eq c (c.comp Puiseux.skyStep) (fun s => S.same s.prop)
    ⟨s,h⟩ ⟨_,S.init⟩

lemma wind_base (W : ArithmeticSystem 2 B.D n) : S.wind (W.pull (proj D)) = 1 := by
  have aux {u v} (e : u = v) h : W.shift u v h = 1 := by subst v; exact W.shift_rfl _
  exact aux ((S.base S.init).trans (S.base (S.turn S.init)).symm) _
