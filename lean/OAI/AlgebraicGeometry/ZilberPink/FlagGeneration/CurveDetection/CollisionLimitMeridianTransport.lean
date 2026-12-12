module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitRadialPath
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Specialization
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-!
# Meridian route and transport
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
namespace MarkedSector
variable (S : MarkedSector D y) {s : ℂ}

open Tangent Filter _root_.Topology
variable {p : B.D.Pt}

def arc (h : s ∈ S.sector) : Path (S.μ s) (S.μ (s+1)) where
  toFun t := S.μ (s + (t:ℝ))
  continuous_toFun := S.cont.comp_continuous
    (continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val))
    (fun _ => S.rotate h _)
  source' := by simp
  target' := by simp

def hoop (h : s ∈ S.sector) {x} (hx : x = S.μ s) :
    Path ((LimitFiber D).loc x) ((LimitFiber D).loc x) :=
  ((S.arc h).map (LimitFiber D).loc.continuous).cast (congrArg _ hx)
    ((congrArg _ hx).trans (S.same h))

variable {n : Type} [DecidableEq n] [Fintype n]

lemma hoop_betti (V : ArithmeticSystem 2 (LimitFiber D) n) (h : s ∈ S.sector) {x} (hx : x = S.μ s) :
    V.betti x x (.mk (S.hoop h hx)) = (S.wind V)⁻¹ := by
  subst x
  rw [← S.winding V h,← V.shift_symm]
  exact V.betti_lift _ _ _ (.mk (S.arc h)) _ (S.same h).symm
    (Path.Homotopic.Quotient.cast_heq ..).symm

lemma wave_one (h : s ∈ S.sector) (e : B.D.loc y = p) :
    (S.wave h e).lift 1 = S.μ s := S.beam_one s

variable [Current]

lemma inertia (h : s ∈ S.sector) (e : B.D.loc y = p) :
    (S.wave h e).inertia = (LimitFiber D).sail (.mk (S.hoop h (S.wave_one h e))) := by
  refine Eq.trans ?_ (sail_forget _ _)
  unfold MarkedRay.inertia Tangent.Edge.inertia
  rw [← Tangent.sail_refl]
  refine D.cove.edge.up_sail _ _ _ _ (fun t => S.ray p (s+(t:ℝ))) ?_ ?_ (fun t => ?_)
    (S.family (continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val))
      (fun _ => S.rotate h _) e)
  · simp; rfl
  · simp; exact S.ray_turn h e
  · change D.cove.edge.Runs _ _ ((LimitFiber D).eval (S.μ (s+(t:ℝ))))
    rw [← S.wave_one (S.rotate h t) e]
    exact (S.wave _ _).runs

lemma inertia_tr (V : ArithmeticSystem 2 (LimitFiber D) n) (h : s ∈ S.sector) (e : B.D.loc y = p) :
    V.tr _ _ (S.wave h e).inertia =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (S.wind V)⁻¹ := by
  rw [S.inertia h e,← V.map_betti,S.hoop_betti]

private def landing (D : CollisionGeometry G) : OrdinarySpecialization D.cove.coast B.D :=
  ⟨D.cove.full.base,proj D,D.cove.letIn_base.symm⟩

omit [Current] in
private lemma home (h : s ∈ S.sector) (e : B.D.loc y = p) :
    (landing D).home (S.wave h e) = y := by
  have := Curves.Covering.t2Space B.D.covering
  have := nhdsGT_neBot_of_exists_gt (show ∃ i : I, 0 < i from ⟨1, zero_lt_one⟩)
  apply tendsto_nhds_unique ((landing D).limit _)
  exact tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun i hi => (S.beam_base h i hi).symm)

omit [Current] in
private lemma sent_eq {H J : Hall} (V : ArithmeticSystem 2 J n) {f g : Hom H J}
    (e : f = g) {x y z w : J.Mark} (h : x = z) (k : y = w)
    {u v : H.Pt} (r : H.Route u v) (a b c d) :
    V.tr x y (f.send a b r) = V.tr z w (g.send c d r) := by subst_vars; rfl

abbrev twinkle {H : Hall} {j : Pass H B.D} {x}
    (R : MarkedSector D (j.lift x)) := R.wave R.init (j.loc_lift x)

lemma base_tr {H : Hall} {j : Pass H B.D} {x x'}
    (R : MarkedSector D (j.lift x)) (R' : MarkedSector D (j.lift x'))
    (V : ArithmeticSystem 2 B.D n) (r : H.Route (H.loc x) (H.loc x')) :
    (V.pull (proj D)).tr _ _ (R.twinkle.up R'.twinkle (j.send rfl rfl r)) =
      (V.pull j).tr x x' r := by
  refine ((landing D).up V _ _ _).trans ?_
  rw [← j.toHom.comp_send]
  have eq : (landing D).base = Hom.id _ := D.cove.origin_base
  exact sent_eq V (show (landing D).base.comp j.toHom = j.toHom from by rw [eq]; rfl)
    (R.home _ _) (R'.home _ _) r _ _ (j.loc_lift x).symm (j.loc_lift x').symm
