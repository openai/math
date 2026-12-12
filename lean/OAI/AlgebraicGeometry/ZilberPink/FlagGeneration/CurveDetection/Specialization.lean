module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothBoundary
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ArithmeticShift
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import Mathlib.Analysis.Convex.Contractible

/-!
# Specialization in the ordinary case
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Tangent Filter _root_.Topology
open scoped unitInterval

variable {D U D' U' : Hall}
variable {H : Hall} {C : Coast D U} {x y : D.Pt}

structure OrdinarySpecialization (C : Coast D U) (H : Hall) where
  full : Hom C.F H
  out : Pass U H
  ext : out.toHom = full.comp C.loc

namespace OrdinarySpecialization

variable (L : OrdinarySpecialization C H)

@[expose] def base : Hom D H := L.full.comp C.base

lemma loc (u) : L.full.pt (C.wet u) = H.loc (L.out.lift u) := by
  rw [L.out.loc_lift,L.ext]; rfl

private lemma lift_exists (a : C.Wave x) :
    ∃ l : C(I,H.Mark), (∀ i, L.full.pt (C.path a i) = H.loc (l i)) ∧
      ∀ i, 0 < i → l i = L.out.lift (a.lift i) := by
  let p := L.full.pt.comp (C.path a).toContinuousMap
  have wet i (hi : 0 < i) : p i = H.loc (L.out.lift (a.lift i)) := by
    change L.full.pt (C.profile _ _ _) = _
    rw [C.profile_pos _ _ _ hi,L.loc]
  have : ContractibleSpace I := (convex_Icc _ _).contractibleSpace (Set.nonempty_Icc.mpr zero_le_one)
  have : LocallyPathConnectedSpace I := (convex_Icc _ _).locallyPathConnectedSpace
  obtain ⟨l,⟨e,h⟩,_⟩ := H.covering.existsUnique_continuousMap_lifts p _ _ (wet 1 zero_lt_one).symm
  refine ⟨l, fun i => (congrFun h i).symm, ?_⟩
  exact fun _ hi => H.covering.eqOn_of_comp_eqOn isPreconnected_Ioi l.continuous.continuousOn
    (L.out.lift.continuous.comp_continuousOn a.cont)
    (fun i hi => (congrFun h i).trans (wet i hi)) (show (0:I)<1 from zero_lt_one) e hi

def home (a : C.Wave x) : H.Mark := (L.lift_exists a).choose 0

lemma limit (a : C.Wave x) :
    Tendsto (fun i => L.out.lift (a.lift i)) (𝓝[>] 0) (𝓝 (L.home a)) :=
  ((L.lift_exists a).choose.continuous.continuousAt (x := 0)).continuousWithinAt.tendsto.congr'
    (eventually_mem_nhdsWithin.mono fun _ => (L.lift_exists a).choose_spec.2 _)

lemma dry (a : C.Wave x) :
    L.full.pt (C.base.pt x) = H.loc (L.home a) := by
  have h := (L.lift_exists a).choose_spec.1 0
  rw [(C.path a).source] at h; exact h

lemma home_loc (a : C.Wave x) : L.base.pt x = H.loc (L.home a) := L.dry a

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma path (V : ArithmeticSystem 2 H n) (a : C.Wave x) :
    V.tr (L.home a) (L.out.lift (a.lift 1))
      (L.full.send (L.dry a) (L.loc _) (C.F.sail (.mk (C.path a)))) = 1 := by
  let p : Path (L.home a) (L.out.lift (a.lift 1)) :=
    ⟨(L.lift_exists a).choose,rfl,(L.lift_exists a).choose_spec.2 _ zero_lt_one⟩
  rw [sending_sail _ _ _ _ (p.map H.loc.continuous) (L.lift_exists a).choose_spec.1]
  exact V.tr_sail _ _ (.mk p)

lemma sendLift (u v) (r) :
    L.out.sendLift u v r =
      L.full.send (L.loc u) (L.loc v) (C.loc.send rfl rfl r) := by
  erw [← C.loc.comp_send]
  exact sending_eq L.ext r

variable [Current]

lemma up (V : ArithmeticSystem 2 H n) (a : C.Wave x) (b : C.Wave y) (r : D.Route x y) :
    (V.pull L.out).tr (a.lift 1) (b.lift 1) (a.up b r) =
      V.tr (L.home a) (L.home b) (L.base.send (L.home_loc a) (L.home_loc b) r) := by
  erw [V.pull_tr, L.sendLift,C.loc_up,
    L.full.send_trans _ (L.dry a), sending_symm, L.full.send_trans _ (L.dry b),
    V.tr_trans _ (L.home a), V.tr_symm, V.tr_trans _ (L.home b),
    L.path, L.path, inv_one, mul_one,one_mul,← C.base.comp_send]
  rfl

lemma inertia_route (a : C.Wave x) :
    L.out.sendLift _ _ a.inertia = .refl _ := by
  erw [L.sendLift,C.loc_inertia,sending_refl]

lemma inertia (V : ArithmeticSystem 2 H n) (a : C.Wave x) :
    (V.pull L.out).tr (a.lift 1) (a.lift 1) a.inertia = 1 := by
  rw [V.pull_tr,L.inertia_route,V.tr_refl]
