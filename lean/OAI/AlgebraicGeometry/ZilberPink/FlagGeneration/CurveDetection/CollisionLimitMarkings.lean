module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitRayCoordinates
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedFibers

/-!
# Compatible markings by a slit

Including adapting PeriodBounds.MarkedSystems.Puiseux.Skies
(e.g. existence through a specified marking).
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

variable {b : NearbyMark B}

structure SlitMarking (D : CollisionGeometry G) (b : NearbyMark B) where
  geo : D.Good
  seat : (LimitFiber D).Mark → ℂ → G.U.Mark
  cont : ContinuousOn (Function.uncurry seat) (canopy D b)
  loc {x τ} (h : InLogDomain D b x τ) : G.U.loc (seat x τ) = bright geo h
  base {x τ} (h : InLogDomain D b x τ) : (pilot G).openBase.lift (seat x τ) = brow D b x τ

lemma slitMarking_exists [CocycleExtension] (g : D.Good) (b : NearbyMark B) :
    Nonempty (SlitMarking D b) := by
  classical
  let p := Classical.arbitrary (canopy D b)
  have hg : SimplyConnectedFibers (pilot G).openBase := (pilot_good g.core).simple
  obtain ⟨z,s,t⟩ := hg.stud (pilot_good g.core).base _ _ (bright_base g p.prop)
  obtain ⟨c,⟨start,wet⟩,_⟩ :=
    G.U.covering.existsUnique_continuousMap_lifts (morning g b) p z t
  let seat (x : (LimitFiber D).Mark) (τ : ℂ) :=
    if h : InLogDomain D b x τ then c ⟨(x,τ),h⟩ else z
  refine ⟨⟨g,seat,?_,?_,?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine c.continuous.congr fun q => ?_
    symm
    change seat _ _ = _
    exact dite_eq_left (show InLogDomain .. from q.prop)
  · intro x τ h; unfold seat; rw [dite_eq_left h]; exact congrFun wet _
  · intro x τ h
    unfold seat; rw [dite_eq_left h]
    exact steady_over (pilot G).openBase isPreconnected_univ c.continuous.continuousOn
      (continuous_brow continuous_subtype_val.fst continuous_subtype_val.snd
        (fun q => q.prop)).continuousOn
      (fun q _ => Eq.trans (congrArg _ (congrFun wet q)) (bright_base g q.prop))
      (Set.mem_univ p) (by rw [start]; exact s) (Set.mem_univ (⟨(x,τ),h⟩ : canopy D b))

namespace SlitMarking
variable (a : SlitMarking D b)
variable {x y : (LimitFiber D).Mark} {τ : ℂ}

lemma coord (h : InLogDomain D b x τ) :
    B.open.coord (G.open.base.pt (G.U.loc (a.seat x τ))) =
      splice (center B (heading D x)) (Puiseux.q τ) := by
  rw [a.loc h,bright_base,brow_coord h]

lemma z (h : InLogDomain D b x τ) :
    G.U.loc (a.seat x τ) G.open.z = offset D x := by
  rw [a.loc h,bright_z]

lemma same (e : (LimitFiber D).loc x = (LimitFiber D).loc y) (h : InLogDomain D b x τ) :
    G.U.loc (a.seat x τ) = G.U.loc (a.seat y τ) := by
  apply G.open.ext_pt
  · refine B.open.injective_coord ?_
    rw [a.coord h,a.coord (h.like e),center,center,heading_loc,heading_loc,e]
  · rw [a.z h,a.z (h.like e),offset_eq e]

lemma rotate (h : InLogDomain D b x τ) :
    G.U.loc (a.seat x τ) = G.U.loc (a.seat x (τ+1)) := by
  apply G.open.ext_pt
  · refine B.open.injective_coord ?_
    rw [a.coord h,a.coord h.rotate,Puiseux.q_add_one]
  · rw [a.z h,a.z h.rotate]

def flow (x : (LimitFiber D).Mark) (τ : ℂ) := (pilot G).lift.lift (a.seat x τ)

lemma flow_loc (h : InLogDomain D b x τ) :
    G.H.loc (a.flow x τ) = warm a.geo h := by
  rw [flow,(pilot G).lift.loc_lift,a.loc h,bright_lift]
