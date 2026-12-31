module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoLorentzComplete -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordVariation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities

-- internal

/-!
# Ray variations in Jacobi coordinates

Work at constant mass-squared (not necessarily positive).
Use a parallel frame whose first column is the raised full momentum.
At fixed slice time, `jcoord` maps a phase variation to

* frame-spatial displacement components (i.e., modulo the ray tangent),
* frame-spatial covariant momentum variation components (the omitted
  zeroth component vanishes for constant mass).

This time-dependent symplectic change of variables converts the *whole*
linearized ray flow (including longitudinal components) to a Jacobi system.
For example, in a parallel null frame the resulting kinetic matrix is degenerate,
reflecting conservation of the pairing of displacement against velocity.

The evolution statement is `Flows.jcoord_deriv`. We derive this by actually varying
geodesics and using curvature, not by coordinate
differentiation of the flow linearization formula. And conversely, given Jacobi data
along an affinely parametrized geodesic, projecting gives a solution of the linearized
ray system: `variation_flow`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Est

open Function Set Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

variable {F : Mat (n+1)}

-- begin internal

open Mat hiding inv_inv
open Coord
open scoped PathEst

-- end internal

/-! ## An invertible symplectic change -/

lemma jbase_mv (F : Mat (n+1)) (v : X n) :
    (jbase F).mv v = X.tail (F.inv.mv (X.cons 0 v)) := /-impl-/ by
  rw [mv_tail_split]
  simp [jbase]

lemma jbase_det (hF : F.det ≠ 0) : (jbase F).det = F 0 0 / F.det := /-impl-/ by
  have k := F.inv.inv_zero_eq_det_slice
  rw [Mat.inv_inv hF, det_inv, inv_inv] at k
  rw [k, mul_div_cancel_left₀ _ hF]
  rfl

lemma Good.jbase_det_ne (h : Good G μ t z)
    (hF : F.det ≠ 0) (hk : F.tp 0 = velocity G μ t z) : (jbase F).det ≠ 0 := /-impl-/ by
  rw [jbase_det hF]
  exact div_ne_zero ((congrFun hk 0).trans_ne h.velocity_pos.ne') hF

lemma Good.jbase_det_pos (h : Good G μ t z)
    (hF : 0 < F.det) (hk : F.tp 0 = velocity G μ t z) : 0 < (jbase F).det := /-impl-/ by
  rw [jbase_det hF.ne']
  exact div_pos (h.velocity_pos.trans_eq (congrFun hk 0).symm) hF

-- begin internal

private lemma frame_drop (hF : F.det ≠ 0) : X.tail (F.inv.mv (F.tp 0)) = 0 := by
  rw [show F.tp 0 = _ from col_eq_mv F 0, inv_mv_mv hF, ← X.cons_one_zero, X.tail_cons]

-- end internal

lemma jbase_reg (hF : F.det ≠ 0) : CAt ⊤ jbase F := /-impl-/ by
  unfold jbase slice; est [smoothAt_inv hF]

lemma Good.Γdot_symm (h : Good G μ t z) : (Γdot G μ t z).Symm := /-impl-/ by
  intro i j
  exact Finset.sum_congr rfl fun k _ =>
    congrArg _ (christ_symm h.metricAt_one k i.succ j.succ)

lemma unjcoord_jcoord (h : (jbase F).det ≠ 0) (w : Phase n) :
    unjcoord G μ t z F (jcoord G μ t z F w) = w := /-impl-/ by
  unfold unjcoord jcoord
  dsimp only
  rw [inv_mv_mv h, tp_inv, mv_inv_mv (by rwa [det_tp]), sub_add_cancel]

lemma jcoord_unjcoord (h : (jbase F).det ≠ 0) (w : Phase n) :
    jcoord G μ t z F (unjcoord G μ t z F w) = w := /-impl-/ by
  unfold unjcoord jcoord
  dsimp only
  rw [mv_inv_mv h, add_sub_cancel_right, tp_inv, inv_mv_mv (by rwa [det_tp])]

lemma Good.omega_jcoord (h : Good G μ t z) (hd : (jbase F).det ≠ 0) (v w : Phase n) :
    omega (jcoord G μ t z F v) (jcoord G μ t z F w) = omega v w := /-impl-/ by
  have e (v w : Phase n) :
      taut (jcoord G μ t z F v) (jcoord G μ t z F w) =
        taut v w - (Γdot G μ t z).bil w.1 v.1 := by
    unfold taut jcoord; dsimp only
    rw [dotProduct_comm, dot_tp_mv, inv_mv_mv hd, sub_dotProduct,
      dotProduct_comm (mv _ _) w.1, bil_eq_dot]
  unfold omega
  rw [e, e, h.Γdot_symm.bil, sub_sub_sub_cancel_right]

lemma Good.omega_unjcoord (h : Good G μ t z) (hd : (jbase F).det ≠ 0) (v w : Phase n) :
    omega (unjcoord G μ t z F v) (unjcoord G μ t z F w) = omega v w := /-impl-/ by
  rw [← h.omega_jcoord hd, jcoord_unjcoord hd, jcoord_unjcoord hd]

/-! ## Geometric interpretation -/

/-- Covariant differential of full momentum. -/
def dMomentum (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)
    (t : ℝ) (z : Phase n) (ds : ℝ) (w : Phase n) : X (n+1) :=
  fderiv ℝ (uncurry (momentum G μ)) (t, z) (ds, w) -
    (conn G (event t z) (event ds w)).tp.mv (momentum G μ t z)

/-- Project a displacement modulo a tangent to obtain a spatial displacement. -/
def proj (v J : X (n+1)) : X n :=
  X.tail (J - (J 0 / v 0) • v)

/-- Phase variation represented by an affine Jacobi pair, after resection at
fixed slice time. -/
def variation (G : X (n+1) → Mat (n+1)) (x v J K : X (n+1)) : Phase n :=
  let dx := proj v J
  (dx, X.tail ((G x).mv K +
    (conn G x (X.cons 0 dx)).tp.mv ((G x).mv v)))

-- begin internal

private lemma event_moves (t : ℝ) (z : Phase n) (ds : ℝ) (w : Phase n) :
    Moves (uncurry event) (t, z) (ds, w) (event t z) (event ds w) := by
  unfold event uncurry; est

-- end internal

lemma Good.dMomentum_eq (h : Good G μ t z) (ds : ℝ) (w : Phase n) :
    dMomentum G μ t z ds w =
      (G (event t z)).mv
        (fderiv ℝ (uncurry (velocity G μ)) (t, z) (ds, w) +
         (conn G (event t z) (event ds w)).mv (velocity G μ t z)) := /-impl-/ by
  have g := (event_moves t z ds w).trans (Moves.of_diff h.metricAt_one.reg.diff1)
  have v := Moves.of_diff (v := (ds, w)) (h.reg_velocity.diff (by decide))
  have p := Moves.of_diff (v := (ds, w)) (h.reg_momentum.diff (by decide))
  have e := p.eq (PathEst.moves_mv g v)
    (h.eventually.mono fun _ k => k.mv_velocity.symm)
  dsimp only [uncurry] at e ⊢
  unfold dMomentum
  rw [e, metric_compat h.metricAt_one, add_mv, mm_mv, mm_mv, h.mv_velocity, mv_add]
  abel

variable {m : ℝ}

lemma Good.dMomentum_dot (h : Good G (fun _ => m) t z) (ds : ℝ) (w : Phase n) :
    dMomentum G (fun _ => m) t z ds w ⬝ᵥ velocity G (fun _ => m) t z = 0 := /-impl-/ by
  rw [h.dMomentum_eq, dotProduct_comm, ← bil_eq_dot]
  have k := event_moves t z ds w
  have d := D_orthogonal (x := uncurry event) (p := (t, z)) h.metricAt_one k.diff
    (h.reg_velocity.diff (by decide)) (c := -m)
    (h.eventually.mono fun _ h => h.bil_velocity) (ds, w)
  unfold D at d
  rw [k.velocity] at d
  exact d

-- begin internal

private lemma shear (h : Good G μ t z) (w : X n) :
    (Γdot G μ t z).mv w =
      X.tail ((conn G (event t z) (X.cons 0 w)).tp.mv (momentum G μ t z)) := by
  funext i
  simp only [Γdot, X.tail, mv_apply, tp_apply, conn, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- temporal summand vanishes
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [X.cons_zero, mul_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [X.cons_succ, christ_symm h.metricAt_one k i.succ j.succ]
  ring

private lemma frame_axis_col (F : Mat (n+1)) (p : X (n+1)) :
    F.tp.mv p 0 = F.tp 0 ⬝ᵥ p := rfl

-- The framed comparison is purely algebraic.
-- * Position variation J is meaningful modulo velocity; choosing representative
--   with zero time component, the map to spatial frame components is `jbase`.
-- * Momentum variation has to be connection-adjusted (the shear); then the same
--   map, dualized, takes its slice components to spatial frame components, as
--   covectors annihilating velocity are dual to that quotient.

private lemma jcoord_frame (h : Good G μ t z) (hF : F.det ≠ 0)
    {c : ℝ} (hk : F.tp 0 = c • velocity G μ t z)
    (w : Phase n) (J p : X (n+1)) (a : ℝ)
    (he : X.cons 0 w.1 = J - a • velocity G μ t z)
    (hp : w.2 - X.tail ((conn G (event t z) (X.cons 0 w.1)).tp.mv (momentum G μ t z)) = X.tail p)
    (ho : velocity G μ t z ⬝ᵥ p = 0) :
    jcoord G μ t z F w = (X.tail (F.inv.mv J), X.tail (F.tp.mv p)) := by
  have hn : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hk
    exact hF (Matrix.det_eq_zero_of_column_eq_zero 0 (congrFun hk))
  have drop := frame_drop hF
  rw [hk, mv_smul, X.tail_smul] at drop
  unfold jcoord
  rw [jbase_mv, he, mv_sub, mv_smul, X.tail_sub, X.tail_smul,
    (smul_eq_zero.mp drop).resolve_left hn, smul_zero, sub_zero, shear h, hp]
  have hz : F.tp.mv p 0 = 0 := by rw [frame_axis_col, hk, smul_dotProduct, ho, smul_zero]
  have hd : (jbase F).tp.det ≠ 0 := by
    rw [det_tp, jbase_det hF]
    refine div_ne_zero ?_ hF
    change F.tp 0 0 ≠ 0
    rw [hk, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hn h.velocity_pos.ne'
  have e := (F.inv.tp).mv_tail_split (F.tp.mv p)
  rw [tp_inv, inv_mv_mv (by rwa [det_tp]), hz, zero_smul, zero_add, ← tp_inv] at e
  change X.tail p = (jbase F).tp.mv _ at e
  rw [e, tp_inv, inv_mv_mv hd]

-- end internal

/-- Frame interpretation for extended phase variations (including variation of
slice time, so subtract off evolution to get the argument to jcoord). -/
lemma Good.jcoord_eq (h : Good G (fun _ => m) t z)
    (hF : F.det ≠ 0) {c : ℝ} (hk : F.tp 0 = c • velocity G (fun _ => m) t z)
    (ds : ℝ) (w : Phase n) :
    let μ := fun _ : X (n+1) => m
    jcoord G μ t z F (w - ds • rhs G μ t z) =
      (X.tail (F.inv.mv (event ds w)), X.tail (F.tp.mv (dMomentum G μ t z ds w))) := /-impl-/ by
  dsimp only
  have e : X.cons 0 (w - ds • rhs G (fun _ => m) t z).1 = event ds w -
      ds • event 1 (rhs G (fun _ => m) t z) := by
    exact X.ext_tail (by simp [event]) (by simp [event])
  refine jcoord_frame h hF hk _ _ _ (ds * tick G (fun _ => m) t z) ?_ ?_
    ((dotProduct_comm ..).trans (h.dMomentum_dot ds w))
  · rw [e, mul_smul, h.base]
  · have d := (Moves.of_diff (h.reg_momentum.diff (by decide))).tail.eq
      ((Moves.id (t, z) (ds, w)).snd.snd) (.of_forall fun _ => X.tail_cons _ _)
    simp only [e, conn_sub, conn_smul, tp_sub, tp_smul, sub_mv, smul_mv, dMomentum, X.tail_sub, d,
      X.tail_smul, h.tail_rhs, Prod.snd_sub, Prod.smul_snd]
    abel

lemma Good.jcoord_variation (h : Good G μ t z)
    (hF : F.det ≠ 0) (hk : F.tp 0 = velocity G μ t z)
    (J : X (n+1)) {K : X (n+1)}
    (ho : (G (event t z)).bil (velocity G μ t z) K = 0) :
    jcoord G μ t z F (variation G (event t z) (velocity G μ t z) J K) =
      (X.tail (F.inv.mv J), X.tail (F.tp.mv ((G (event t z)).mv K))) := /-impl-/ by
  refine jcoord_frame h hF (c := 1) (by simpa) _ _ _ (J 0 / velocity G μ t z 0) ?_ ?_
    ((bil_eq_dot ..).symm.trans ho)
  · dsimp only [variation, proj]
    exact X.ext_tail (by simp [div_mul_cancel₀ _ h.velocity_pos.ne']) (X.tail_cons ..)
  · dsimp only [variation]
    rw [X.tail_add, h.mv_velocity, add_sub_cancel_right]

/-! ## Tidal form -/

variable {x : X (n+1)}

-- begin internal

private def tidalFrame (G : X (n+1) → Mat (n+1)) (x : X (n+1)) (F : Mat (n+1)) :=
  ((G x).mm (tidalOp G x (F.tp 0))).pull F

private lemma tidalFrame_eq : tidal G x F = (tidalFrame G x F).slice := by
  funext i j
  unfold tidal tidalFrame slice
  rw [← bil_col, bil_eq_dot, bil_eq_dot, mm_mv, tidalOp_mv]
  rfl

private lemma tidalFrame_symm (h : MetricAt 2 G x) : (tidalFrame G x F).Symm :=
  (tidalOp_symm h _).pull F

private lemma tidalFrame_col (i) : tidalFrame G x F i 0 = 0 := by
  rw [tidalFrame, ← bil_col, bil_eq_dot]
  rw [show F.col 0 = F.tp 0 from rfl, mm_mv, tidalOp_self, mv_zero, dotProduct_zero]

private lemma tidalFrame_row (h : MetricAt 2 G x) (i) : tidalFrame G x F 0 i = 0 :=
  (tidalFrame_symm h 0 i).trans (tidalFrame_col i)

-- end internal

lemma tidal_symm (h : MetricAt 2 G x) (F : Mat (n+1)) : (tidal G x F).Symm := /-impl-/ by
  rw [tidalFrame_eq]
  exact slice_symm (tidalFrame_symm h)

lemma tidal_trace (h : MetricAt 2 G x) (hF : F.det ≠ 0) :
    (((G x).pull F).inv.slice.mm (tidal G x F)).tr =
      - (ric G x).bil (F.tp 0) (F.tp 0) := /-impl-/ by
  rw [tidalFrame_eq, ← tidalOp_tr]
  have e : ((G x).pull F).trace (tidalFrame G x F).tp = (tidalOp G x (F.tp 0)).tr := by
    rw [tidalFrame, tp_pull, trace_pull _ _ hF]
    change ((G x).inv.mm ((G x).mm _)).tr = _
    rw [← mm_assoc, inv_mm_self h.det, one_mm]
  rw [← e]
  change _ = (((G x).pull F).inv.mm (tidalFrame G x F)).tr
  unfold tr mm slice
  simp only [Fin.sum_univ_succ, tidalFrame_col, tidalFrame_row h, mul_zero, Finset.sum_const_zero,
    zero_add]

/-! ## Dynamics -/

-- begin internal
-- First, dynamics using the geometric description. In frame variables, a field J
-- and its covariant derivative K give this state; we allow a multiple of velocity
-- in the first Jacobi equation, as well as a lapse (fDyn).

private def fState (G : X (n+1) → Mat (n+1)) (x : X (n+1)) (E : Mat (n+1)) (J K : X (n+1)) :
    Phase n :=
  (X.tail (E.inv.mv J), X.tail (E.tp.mv ((G x).mv K)))

-- The shift (J,K) ↦ (K,tidalOp J) manifests as jrhs in frame variables.

private lemma fAlgebra {v K : X (n+1)} (hg : MetricAt 2 G x)
    (hF : F.det ≠ 0) (hk : F.tp 0 = v) (ho : (G x).bil v K = 0) (J : X (n+1)) :
    jrhs G x F (fState G x F J K) = fState G x F K ((curvOp G x v J).mv v) := by
  subst v
  have hz : F.tp.mv ((G x).mv K) 0 = 0 := by rw [frame_axis_col, ← bil_eq_dot]; exact ho
  unfold jrhs fState
  dsimp only
  congr 1
  · have e := ((G x).pull F).inv.mv_tail_split (F.tp.mv ((G x).mv K))
    rw [hz, zero_smul, zero_add] at e
    rw [← e, inv_pull_mv _ hF, inv_mv_mv hg.det]
  · rw [tidalFrame_eq]
    have k : (tidalFrame G x F).tp 0 = 0 := funext tidalFrame_col
    have e := (tidalFrame G x F).mv_tail_split (F.inv.mv J)
    rw [k, X.tail_zero, smul_zero, zero_add] at e
    rw [← e, tidalFrame, pull, mm_mv, mm_mv, mv_inv_mv hF, mm_mv, tidalOp_mv]

attribute [local est_unfold] CovAt CoAt

private lemma fDyn {x J K : ℝ → X (n+1)} {E : ℝ → Mat (n+1)} {I : Set ℝ}
    {v : X (n+1)} {a b : ℝ} (hg : MetricAt 2 G (x t))
    (hx : HasDerivWithinAt x (a • v) I t)
    (hE : HasDerivWithinAt E (- (conn G (x t) (a • v)).mm (E t)) I t)
    (hF : (E t).det ≠ 0) (hk : (E t).tp 0 = v)
    (hJ : CovAt G (x t) (a • v) J (b • v + a • K t) I t)
    (hK : CovAt G (x t) (a • v) K (a • (curvOp G (x t) v (J t)).mv v) I t)
    (ho : (G (x t)).bil v (K t) = 0) :
    HasDerivWithinAt (fun u => fState G (x u) (E u) (J u) (K u))
      (a • jrhs G (x t) (E t) (fState G (x t) (E t) (J t) (K t))) I t := by
  have c := (covAt_iff_coAt (hg.lower (by decide)) hx).mp hK
  rw [fAlgebra hg hF hk ho]
  unfold fState
  est
  subst v
  rw [dInv, neg_mm, mm_assoc _ (E t), mm_inv hF, mm_one, mm_neg, neg_neg, mm_mv,
    mv_sub, sub_add_cancel, tp_neg, tp_mm, neg_mv, mm_mv]
  simp [mv_add, frame_drop hF]

-- Apply to non-affine geodesic families (time lapse `a`).

private lemma family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {x v : ℝ → P → X (n+1)} {a : ℝ → P → ℝ} {E : ℝ → Mat (n+1)} {p : P}
    (hg : MetricAt 2 G (x t p))
    (hx : CAt 1 (uncurry x) (t, p)) (hv : CAt 1 (uncurry v) (t, p)) (ha : CAt 1 (uncurry a) (t, p))
    (dx : ∀ᶠ q in 𝓝 (t, p), HasDerivAt (fun u => x u q.2) (a q.1 q.2 • v q.1 q.2) q.1)
    (dv : ∀ᶠ q in 𝓝 (t, p), CovAt G (x q.1 q.2) (a q.1 q.2 • v q.1 q.2)
      (fun u => v u q.2) 0 univ q.1)
    (hb : ∀ᶠ b in 𝓝 p, (G (x t b)).bil (v t b) (v t b) = -m)
    (hE : HasDerivAt E (- (conn G (x t p) (a t p • v t p)).mm (E t)) t)
    (hF : (E t).det ≠ 0) (hk : (E t).tp 0 = v t p)
    (w : P) :
    let Y u := fState G (x u p) (E u) (fderiv ℝ (x u) p w) (D G (x u) w (v u) p)
    HasDerivAt Y (a t p • jrhs G (x t p) (E t) (Y t)) t := by
  have hag : CAt 1 (uncurry (fun u b => a u b • v u b)) (t, p) := ha.smul hv
  have dv' : DifferentiableAt ℝ (v t) p := hv.right.diff1
  have da' : DifferentiableAt ℝ (a t) p := ha.right.diff1
  have g := hg.lower (show 1 ≤ 2 by decide)
  dsimp only
  rw [← hasDerivWithinAt_univ]
  refine fDyn (b := fderiv ℝ (a t) p w) hg
    dx.self_of_nhds.hasDerivWithinAt hE.hasDerivWithinAt hF hk ?_ ?_
    (D_orthogonal g hx.right.diff1 dv' hb w)
  · -- First equation: torsion-free; varying the lapse contributes only
    -- a multiple of velocity.
    have d := covAt_variation g hx hag dx w
    have e : D G (x t) w (fun b => a t b • v t b) p =
        fderiv ℝ (a t) p w • v t p + a t p • D G (x t) w (v t) p := by
      rw [D, D, ((Moves.of_diff da').smul (Moves.of_diff dv')).velocity, mv_smul, smul_add]
      abel
    rw [e] at d
    exact d
  · -- Second equation: commute to get curvature.
    have d := covAt_D hg hx hag hv (W := fun _ _ => 0) contDiffAt_const dx dv w
    have e (A) : curvOp G (x t p) (a t p • v t p) A = a t p • curvOp G (x t p) (v t p) A := by
      funext i j
      simp [curvOp]
    rw [e, smul_mv, D, fderiv_fun_const] at d
    simpa using d

private lemma Flows.frame_deriv (h : Flows G μ s t z) (F : Mat (n+1)) :
    HasDerivAt (fun u => (transport G μ s u z).mm F)
      (- (conn G (event t (flow G μ s t z)) (event 1 (rhs G μ t (flow G μ s t z)))).mm
        ((transport G μ s t z).mm F)) t := by
  have d := (PathEst.moves_mm (Moves.of_deriv h.transport_deriv) (Moves.const _ _ F)).to_deriv
  simpa [mm_assoc] using d

private lemma Flows.frame_det (h : Flows G μ s t z) (hF : F.det ≠ 0) :
    ((transport G μ s t z).mm F).det ≠ 0 := by
  rw [det_mm]; exact mul_ne_zero h.transport_det_pos.ne' hF

private lemma Flows.frame_col (h : Flows G (fun _ => m) s t z)
    (hk : F.tp 0 = velocity G (fun _ => m) s z) :
    ((transport G (fun _ => m) s t z).mm F).tp 0 =
      velocity G (fun _ => m) t (flow G (fun _ => m) s t z) :=
  (col_mm _ F 0).trans ((congrArg _ hk).trans h.transport_velocity)

private lemma state_eq (f : Phase n → Phase n) (p : Phase n) (hf : DifferentiableAt ℝ f p)
    (h : Good G (fun _ => m) t (f p))
    (hF : F.det ≠ 0) (hk : F.tp 0 = velocity G (fun _ => m) t (f p))
    (w : Phase n) :
    let μ := fun _ : X (n+1) => m
    let x y := event t (f y)
    jcoord G μ t (f p) F (fderiv ℝ f p w) =
      fState G (x p) F (fderiv ℝ x p w) (D G x w (fun y => velocity G μ t (f y)) p) := by
  dsimp only [fState, D]
  have r := (Moves.const p w t).pair (Moves.of_diff hf)
  have e := (r.trans (event_moves ..)).velocity
  have d := (r.trans (Moves.of_diff (h.reg_velocity.diff (by decide)))).velocity
  have q := h.jcoord_eq hF (c := 1) (by simpa) 0 (fderiv ℝ f p w)
  dsimp only [uncurry] at e d
  dsimp only at q
  rw [zero_smul, sub_zero, h.dMomentum_eq] at q
  rw [e, d]
  exact q

-- end internal

/-- The linearized ray flow solves the Jacobi system in these coordinates. -/
lemma Flows.jcoord_deriv (h : Flows G (fun _ => m) s t z)
    (hF : F.det ≠ 0) (hk : F.tp 0 = velocity G (fun _ => m) s z) (w : Phase n) :
    let μ := fun _ : X (n+1) => m
    let y u := flow G μ s u z
    let E u := (transport G μ s u z).mm F
    let p u := jcoord G μ u (y u) (E u) (fderiv ℝ (flow G μ s u) z w)
    HasDerivAt p (tick G μ t (y t) • jrhs G (event t (y t)) (E t) (p t)) t := /-impl-/ by
  intro μ y E p
  let f := flow G μ s
  let x u b := event u (f u b)
  let v u b := velocity G μ u (f u b)
  let a u b := tick G μ u (f u b)
  let Y u := fState G (x u z) (E u) (fderiv ℝ (x u) z w) (D G (x u) w (v u) z)
  -- Apply the interpretation, then the dynamics lemma for families.
  have eq : p =ᶠ[𝓝 t] Y := by
    filter_upwards [isOpen_flows.mem_nhds h] with u hu
    change Flows G μ s u z at hu
    exact state_eq _ _ hu.differentiableAt hu.good (hu.frame_det hF) (hu.frame_col hk) w
  rw [eq.eq_of_nhds]
  let A (q : ℝ × Phase n) := (q.1, f q.1 q.2)
  have d : CAt 1 A (t, z) := contDiffAt_fst.prodMk h.reg.right
  have ev : ∀ᶠ q in 𝓝 (t, z), Flows G μ s q.1 q.2 :=
    ((Continuous.prodMk_right s).tendsto _).eventually h.eventually
  have de := h.frame_deriv F
  rw [h.good.base] at de
  refine (family (m := m) (x := x) (v := v) (a := a) (E := E) (p := z) h.good.metric.metricAt
    ?_ ?_ ?_ ?_ ?_ ?_ de (h.frame_det hF) (h.frame_col hk) w).congr_of_eventuallyEq eq
  · exact ((event_reg _ _).lower le_top).chain (x := (t, z)) (f := A) d
  · exact (h.good.reg_velocity.lower (by decide)).chain (x := (t, z)) (f := A) d
  · exact (h.good.reg_tick.lower (by decide)).chain (x := (t, z)) (f := A) d
  · exact ev.mono fun _ k => k.event_deriv.congr_deriv k.good.base
  · filter_upwards [ev] with q k
    simpa only [one_mul] using! (k.along (I := univ)).parallel
  · exact (((Continuous.prodMk_right t).tendsto z).eventually ev).mono fun _ k =>
      k.good.bil_velocity

/-! ## From affine Jacobi pairs to ray variations -/

-- begin internal

private lemma has_frame {v : X (n+1)} (h : 0 < v 0) :
    ∃ F : Mat (n+1), F.det ≠ 0 ∧ F.tp 0 = v := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := 1
  refine ⟨A.updateCol 0 v, ?_, funext fun _ => A.updateCol_self ..⟩
  change (A.updateCol 0 v).det ≠ 0
  rw [← Matrix.cramer_apply, show A.cramer = 1 from Matrix.cramer_one]
  exact h.ne'

private lemma wronskian {p q : ℝ → Phase n} {I : Set ℝ}
    (h : MetricAt 2 G x)
    (hp : HasDerivWithinAt p (jrhs G x F (p t)) I t)
    (hq : HasDerivWithinAt q (jrhs G x F (q t)) I t) :
    HasDerivWithinAt (fun u => omega (q u) (p u)) 0 I t := by
  have kinet := slice_symm (h.isMetric.symm.pull F).inv
  unfold omega taut
  est
  dsimp only [jrhs]
  rw [dotProduct_comm ((tidal _ _ _).mv _), dotProduct_comm ((tidal _ _ _).mv _)]
  simp only [← bil_eq_dot]
  rw [kinet.bil, (tidal_symm h F).bil, sub_self]

-- end internal

/-- Resection of an affine Jacobi pair with fixed-mass constraint solves
the linearized ray system. -/
lemma variation_flow {x v J K : ℝ → X (n+1)}
    (hg : ∀ u ∈ uIcc s t, TemporalAt 2 G (x u))
    (h : Coord.Geodesic G x v (uIcc s t)) (hj : Coord.Jacobi G x v J K (uIcc s t))
    (hb : (G (x s)).bil (v s) (v s) = -m)
    (ht : ∀ u ∈ uIcc s t, 0 < v u 0)
    (ho : (G (x s)).bil (v s) (K s) = 0) :
    let w u := variation G (x u) (v u) (J u) (K u)
    w t = fderiv ℝ (flow G (fun _ => m) (x s 0) (x t 0))
      (state G (x s) (v s)) (w s) := /-impl-/ by
  intro w
  let I := uIcc s t
  let μ := fun _ : X (n+1) => m
  let T u := x u 0
  let z := state G (x s) (v s)
  let y u := flow G μ (T s) (T u) z
  have hs : s ∈ I := left_mem_uIcc
  have ht' : t ∈ I := right_mem_uIcc
  have dT u (hu : u ∈ I) := PathEst.within_eval (h.deriv u hu) 0
  have g u (hu : u ∈ I) : Flows G μ (T s) (T u) z := (flow_on_geodesic h hg hb ht hu).1
  have ev u (hu : u ∈ I) : velocity G μ (T u) (y u) = v u :=
    (flow_on_geodesic h hg hb ht hu).2.2
  have ex u (hu : u ∈ I) : event (T u) (y u) = x u := by
    unfold y z T
    rw [(flow_on_geodesic h hg hb ht hu).2.1, event_state]
  have tick1 u (hu : u ∈ I) : v u 0 * tick G μ (T u) (y u) = 1 := by
    rw [(g u hu).good.tick_eq, ev u hu, mul_inv_cancel₀ (ht u hu).ne']
  have orth' u (hu : u ∈ I) : (G (x u)).bil (v u) (K u) = 0 :=
    (hj.pair_vel h (fun r hr => (hg r hr).metricAt) ordConnected_uIcc hs hu).1.trans ho

  -- Choose and parallel transport a frame.
  obtain ⟨F, hF, hk⟩ := has_frame (g t ht').start.velocity_pos
  let E u := (transport G μ (T s) (T u) z).mm F
  have hd u (hu : u ∈ I) := (g u hu).frame_det hF
  have hc u (hu : u ∈ I) : (E u).tp 0 = velocity G μ (T u) (y u) := (g u hu).frame_col hk
  have de u (hu : u ∈ I) :
      HasDerivWithinAt E (- (conn G (x u) (v u)).mm (E u)) I u := by
    refine (((g u hu).frame_deriv F).scomp_hasDerivWithinAt u (dT u hu)).congr_deriv ?_
    rw [(g u hu).good.base, ex u hu, ev u hu, conn_smul, smul_mm,
      smul_neg, smul_smul, tick1 u hu, one_smul]

  -- Framed solution from the affine Jacobi pair.
  let p u := fState G (x u) (E u) (J u) (K u)
  have dp u (hu : u ∈ I) : HasDerivWithinAt p (jrhs G (x u) (E u) (p u)) I u := by
    have d := fDyn (J := J) (K := K) (E := E) (a := 1) (b := 0) (hg u hu).metricAt
      (by simpa using h.deriv u hu) (by simpa using de u hu) (hd u hu)
      ((hc u hu).trans (ev u hu))
      (by simpa using hj.first u hu) (by simpa using hj.second u hu) (orth' u hu)
    rw [one_smul] at d
    exact d
  have ep u (hu : u ∈ I) : jcoord G μ (T u) (y u) (E u) (w u) = p u := by
    have d := (g u hu).good.jcoord_variation (hd u hu) (hc u hu) (J u) (K := K u)
    rw [ex u hu, ev u hu] at d
    exact d (orth' u hu)

  -- Test w symplectically against an arbitrary solution of the
  -- linearized ray system; in Jacobi coordinates this is Wronskian conservation.
  apply omega_ext
  intro r
  obtain ⟨r, rfl⟩ := (bijective_of_symplectic (g t ht').symplectic).2 r
  let l u := fderiv ℝ (flow G μ (T s) (T u)) z r
  let q u := jcoord G μ (T u) (y u) (E u) (l u)
  have dq u (hu : u ∈ I) : HasDerivWithinAt q (jrhs G (x u) (E u) (q u)) I u := by
    refine (((g u hu).jcoord_deriv hF hk r).scomp_hasDerivWithinAt u (dT u hu)).congr_deriv ?_
    rw [smul_smul, tick1 u hu, one_smul, ex u hu]
  have e u (hu : u ∈ I) : omega (q u) (p u) = omega (l u) (w u) := by
    rw [← ep u hu]
    exact (g u hu).good.omega_jcoord ((g u hu).good.jbase_det_ne (hd u hu) (hc u hu)) _ _
  have c := PathInt.const (fun u => omega (q u) (p u)) ordConnected_uIcc hs ht'
    fun u hu => wronskian (hg u hu).metricAt (dp u hu) (dq u hu)
  have ls : l s = r := by simp [l, show flow G μ (T s) (T s) = id from funext fun _ => flow_self]
  rw [(g t ht').symplectic, ← e t ht', c, e s hs, ls]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
