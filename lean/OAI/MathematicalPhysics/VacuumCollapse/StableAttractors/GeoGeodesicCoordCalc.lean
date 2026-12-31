module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Coordinate connection calculus

* Connection matrix: pullback and commutator curvature formula.
* Tidal curvature operator.
* Covariant derivatives along paths: raise and lower indices, metric
  compatibility, coordinate covariance. Use change of unknowns for
  equations of the form `A' + U A = w`; the metric intertwines
  connection with dual connection.
* Test a Hamilton ray against a vector field.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped TensRing
open Mat
open Function Set Filter Topology

variable {d : ℕ} {G : X d → Mat d}

/-! ## Connection -/

section Connection
open scoped Est

variable (G) (x v : X d)

lemma conn_zero : conn G x 0 = 0 := /-impl-/ by
  funext i j
  simp [conn]

lemma conn_add (w : X d) : conn G x (v+w) = conn G x v + conn G x w := /-impl-/ by
  funext i j
  simp [conn, mul_add, Finset.sum_add_distrib]

lemma conn_sub (w : X d) : conn G x (v-w) = conn G x v - conn G x w := /-impl-/ by
  funext i j
  simp [conn, mul_sub, Finset.sum_sub_distrib]

lemma conn_smul (a : ℝ) : conn G x (a • v) = a • conn G x v := /-impl-/ by
  funext i j
  simp only [conn, Pi.smul_apply, smul_eq_mul]
  tens_ring

lemma conn_mv (w : X d) (i : Fin d) : (conn G x v).mv w i = (christ G x i).bil v w := /-impl-/ by
  unfold conn mv bil
  tens_ring

variable {G x}

lemma conn_congr {H : X d → Mat d} (he : G x = H x) (hf : fderiv ℝ G x = fderiv ℝ H x) (v : X d) :
    conn G x v = conn H x v := /-impl-/ by
  unfold conn christ pd
  rw [he, hf]

lemma conn_reg {k : ℕ∞} (h : MetricAt (k+1) G x) (v : X d) :
    CAt k (uncurry (conn G)) (x, v) := /-impl-/ by
  unfold uncurry conn
  est [h.reg]
  exact h.det

lemma conn_symm (h : MetricAt 1 G x) (v w : X d) :
    (conn G x v).mv w = (conn G x w).mv v := /-impl-/ by
  funext i
  rw [conn_mv, conn_mv, (christ_symm h i).bil]

-- begin internal

private lemma dm (G : X d → Mat d) (x v : X d) (i j : Fin d) :
    fderiv ℝ G x v i j = ∑ k, v k * pd k G x i j := by
  simp only [fderiv_eq_sum, Finset.sum_apply]
  rfl

-- end internal

lemma metric_compat (h : MetricAt 1 G x) (v : X d) :
    fderiv ℝ G x v = (conn G x v).tp.mm (G x) + (G x).mm (conn G x v) := /-impl-/ by
  funext i j
  simp only [dm, pd_metric h]
  dsimp only [Pi.add_apply, mm, tp, conn]
  tens_ring

lemma conn_pull {F : X d → X d} (hf : CAt 2 F x) (hd : (jac F x).det ≠ 0)
    (hg : MetricAt 1 G (F x)) (v : X d) :
    (jac F x).mm (conn (pullMetric F G) x v) =
      fderiv ℝ (jac F) x v +
      (conn G (F x) ((jac F x).mv v)).mm (jac F x) := /-impl-/ by
  have aux (i a b) : pd i (jac F) x a b = pd i (pd b F) x a := pd_jac_apply hf ..
  funext a b
  simp only [Pi.add_apply, dm, aux, pd_pd_of_pullChrist hd (christ_pull hg hf hd)]
  dsimp only [Pi.sub_apply, mv_apply, jac_apply, mm_apply, conn, bil]
  tens_ring

lemma curvOp_reg {k : ℕ∞} (h : MetricAt (k+2) G x) (v w : X d) :
    CAt k (fun q => curvOp G q.1 q.2.1 q.2.2) (x, v, w) := /-impl-/ by
  unfold curvOp
  est [h.reg]
  exact h.det

lemma curvOp_eq (h : MetricAt 2 G x) (v w : X d) :
    curvOp G x v w =
      fderiv ℝ (fun y => conn G y w) x v - fderiv ℝ (fun y => conn G y v) x w +
      (conn G x v).mm (conn G x w) - (conn G x w).mm (conn G x v) := /-impl-/ by
  have aux (a : X d) (i j r : Fin d) :
      pd r (fun y => conn G y a) x i j = ∑ k, pd r (christ G) x i k j * a k := by
    have hΓ := Moves.of_diff (v := axis (X d) r) (christ_reg h.reg h.det).diff1
    have m := variation (fun y i j => ∑ k, christ G y i k j * a k) x (axis _ r)
    simpa using! congrFun (congrFun m.velocity i) j
  funext i j
  simp only [Pi.add_apply, Pi.sub_apply, dm, aux]
  dsimp only [curvOp, bil, curvature, mm, conn]
  tens_ring

lemma curvOp_riem (G : X d → Mat d) (x v w : X d) :
    (G x).mm (curvOp G x v w) = fun i j => (riem G x i j).bil v w := /-impl-/ by
  funext i j
  unfold mm curvOp bil riem
  tens_ring

end Connection

/-! ## Tidal curvature -/

section

variable (G) (x v : X d)

/-- Tidal operator J ↦ R(v,J)v in the Jacobi equation (sign: on RHS). -/
def tidalOp : Mat d := fun i j =>
  ∑ a, ∑ b, curvature (christ G) x i a b j * v a * v b

lemma tidalOp_mv (u : X d) :
    (tidalOp G x v).mv u = (curvOp G x v u).mv v := /-impl-/ by
  funext i
  unfold tidalOp mv curvOp bil
  tens_ring

-- begin internal

private lemma curvature_skew (i j k l) :
    curvature (christ G) x i j k l = -curvature (christ G) x i j l k := by
  unfold curvature
  tens_ring

-- end internal

lemma tidalOp_self : (tidalOp G x v).mv v = 0 := /-impl-/ by
  funext i
  simp only [mv, tidalOp, Pi.zero_apply]
  tens_ring [curvature_skew G x]

lemma tidalOp_tr : (tidalOp G x v).tr = - (ric G x).bil v v := /-impl-/ by
  unfold tr tidalOp ric bil
  tens_ring [curvature_skew G x]

variable {G x v}

lemma tidalOp_symm (h : MetricAt 2 G x) (v : X d) : ((G x).mm (tidalOp G x v)).Symm := /-impl-/ by
  have e (i a b j) : riem G x i a b j = riem G x j b a i := by
    rw [riem_exchange h, riem_skew_left h, riem_skew_right, neg_neg]
  have f (i j) : (G x).mm (tidalOp G x v) i j =
      ∑ a, ∑ b, riem G x i a b j * v a * v b := by
    unfold mm tidalOp riem
    tens_ring
  intro i j
  rw [f, f]
  tens_ring [e]

lemma tidalOp_orth (h : MetricAt 2 G x) (v u : X d) :
    (G x).bil v ((tidalOp G x v).mv u) = 0 := /-impl-/ by
  rw [bil_eq_dot, ← mm_mv, ← bil_eq_dot, (tidalOp_symm h v).bil,
    bil_eq_dot, mm_mv, tidalOp_self, mv_zero, dotProduct_zero]

end

/-! ## Covariant derivatives -/

namespace Coord

variable {I J : Set ℝ} {s t : ℝ} {x y v w : X d} {A B : ℝ → X d}

namespace CovAt

lemma mono (h : CovAt G x v A w I t) (hJI : J ⊆ I) : CovAt G x v A w J t := /-impl-/
  HasDerivWithinAt.mono h hJI

lemma congr (h : CovAt G x v A w I t) (ht : t ∈ I) (he : A =ᶠ[𝓝[I] t] B) :
    CovAt G x v B w I t := /-impl-/ by
  have e := he.self_of_nhdsWithin ht
  unfold CovAt
  rw [← e]
  exact HasDerivWithinAt.congr_of_eventuallyEq h he.symm e.symm

lemma continuousWithinAt (h : CovAt G x v A w I t) : ContinuousWithinAt A I t := /-impl-/
  HasDerivWithinAt.continuousWithinAt h

lemma unique (h : CovAt G x v A w I t) (h' : CovAt G x v A y I t)
    (hu : UniqueDiffWithinAt ℝ I t) : w = y := /-impl-/
  sub_left_inj.mp (hu.eq_deriv _ h h')

lemma zero : CovAt G x v (fun _ => 0) 0 I t := /-impl-/ by
  simpa only [CovAt, mv_zero, sub_zero] using hasDerivWithinAt_const t I (0 : X d)

lemma add (h : CovAt G x v A w I t) (g : CovAt G x v B y I t) :
    CovAt G x v (fun s => A s + B s) (w+y) I t := /-impl-/ by
  refine (HasDerivWithinAt.fun_add h g).congr_deriv ?_
  rw [mv_add]
  abel

lemma sub (h : CovAt G x v A w I t) (g : CovAt G x v B y I t) :
    CovAt G x v (fun s => A s - B s) (w-y) I t := /-impl-/ by
  refine (HasDerivWithinAt.fun_sub h g).congr_deriv ?_
  rw [mv_sub]
  abel

lemma smul (h : CovAt G x v A w I t) {f : ℝ → ℝ} {a : ℝ}
    (hf : HasDerivWithinAt f a I t) :
    CovAt G x v (fun s => f s • A s) (a • A t + f t • w) I t := /-impl-/ by
  refine (hf.fun_smul h).congr_deriv ?_
  rw [mv_smul, smul_sub]
  abel

lemma const_smul (h : CovAt G x v A w I t) (a : ℝ) :
    CovAt G x v (fun s => a • A s) (a • w) I t := /-impl-/ by
  simpa using h.smul (hasDerivWithinAt_const t I a)

lemma comp {f : ℝ → ℝ} {a : ℝ} (h : CovAt G x v A w I (f s))
    (hf : HasDerivWithinAt f a J s) (hm : MapsTo f J I) :
    CovAt G x (a • v) (A ∘ f) (a • w) J s := /-impl-/ by
  unfold CovAt
  rw [conn_smul, smul_mv, ← smul_sub]
  exact HasDerivWithinAt.scomp _ h hf hm

end CovAt

lemma CoAt.dot (h : CoAt G x v A w I t) (g : CovAt G x v B y I t) :
    HasDerivWithinAt (fun s => A s ⬝ᵥ B s) (w ⬝ᵥ B t + A t ⬝ᵥ y) I t := /-impl-/ by
  refine (PathEst.within_dot h g).congr_deriv ?_
  rw [add_dotProduct, dotProduct_sub, dotProduct_comm ((conn _ _ _).tp.mv _), dot_tp_mv]
  ring

variable {q : ℝ → X d}

-- begin internal

private def Change (I : Set ℝ) (t : ℝ) (L : ℝ → Mat d) (U V : Mat d) :=
  (L t).det ≠ 0 ∧ HasDerivWithinAt L ((L t).mm U - V.mm (L t)) I t

variable {L : ℝ → Mat d} {U V : Mat d}

private lemma Change.inv (h : Change I t L U V) : Change I t (fun s => (L s).inv) V U := by
  refine ⟨by simpa using h.1, ?_⟩
  have m := PathEst.moves_inv (Moves.id (L t) ((L t).mm U - V.mm (L t))) h.1
  refine (PathEst.within_moves h.2 m).congr_deriv ?_
  simp only [dInv, mm_sub, sub_mm, mm_assoc, mm_inv h.1, mm_one]
  rw [← mm_assoc, inv_mm_self h.1, one_mm, neg_sub]

private lemma Change.tp (h : Change I t L U V) :
    Change I t (fun s => (L s).tp) (-V.tp) (-U.tp) := by
  refine ⟨by simpa using h.1, ?_⟩
  refine (PathEst.within_moves h.2 (PathEst.moves_tp (Moves.id ..))).congr_deriv ?_
  simp only [tp_sub, tp_mm, mm_neg, neg_mm, sub_neg_eq_add]
  abel

private lemma Change.map (h : Change I t L U V)
    (ha : HasDerivWithinAt A (w - U.mv (A t)) I t) :
    HasDerivWithinAt (fun s => (L s).mv (A s)) ((L t).mv w - V.mv ((L t).mv (A t))) I t := by
  refine (PathEst.within_mv h.2 ha).congr_deriv ?_
  simp only [sub_mv, mm_mv, mv_sub]
  abel

private lemma Change.iff (h : Change I t L U V) (A : ℝ → X d) (w : X d) :
    HasDerivWithinAt A (w - U.mv (A t)) I t ↔
      HasDerivWithinAt (fun s => (L s).mv (A s)) ((L t).mv w - V.mv ((L t).mv (A t))) I t := by
  refine ⟨h.map, fun ha => ?_⟩
  have z := h.inv.map ha
  simp only [inv_mv_mv h.1] at z
  refine z.congr_of_eventuallyEq ?_ (inv_mv_mv h.1 _).symm
  filter_upwards [h.2.continuousWithinAt.eventually (isOpen_det.eventually_mem h.1)] with s hs
  exact (inv_mv_mv hs _).symm

private lemma change_metric (hg : MetricAt 1 G (q t)) (hq : HasDerivWithinAt q v I t) :
    Change I t (fun s => G (q s)) (conn G (q t) v) (-(conn G (q t) v).tp) := by
  refine ⟨hg.det, ?_⟩
  refine (PathEst.within_moves hq (Moves.of_diff hg.reg.diff1)).congr_deriv ?_
  rw [metric_compat hg, neg_mm, sub_neg_eq_add, add_comm]

-- end internal

lemma covAt_iff_coAt (hg : MetricAt 1 G (q t)) (hq : HasDerivWithinAt q v I t) :
    CovAt G (q t) v A w I t ↔
      CoAt G (q t) v (fun s => (G (q s)).mv (A s)) ((G (q t)).mv w) I t := /-impl-/ by
  simpa [CoAt, CovAt] using (change_metric hg hq).iff A w

lemma coAt_iff_covAt (hg : MetricAt 1 G (q t)) (hq : HasDerivWithinAt q v I t) :
    CoAt G (q t) v A w I t ↔
      CovAt G (q t) v (fun s => (G (q s)).inv.mv (A s)) ((G (q t)).inv.mv w) I t := /-impl-/ by
  simpa [CoAt, CovAt] using (change_metric hg hq).inv.iff A w

lemma CovAt.bil (h : CovAt G (q t) v A w I t) (g : CovAt G (q t) v B y I t)
    (hg : MetricAt 1 G (q t)) (hq : HasDerivWithinAt q v I t) :
    HasDerivWithinAt (fun s => (G (q s)).bil (A s) (B s))
      ((G (q t)).bil w (B t) + (G (q t)).bil (A t) y) I t := /-impl-/ by
  have z := ((covAt_iff_coAt hg hq).mp g).dot h
  simp_rw [dotProduct_comm (Mat.mv _ _), ← bil_eq_dot] at z
  rwa [add_comm]

/-- Change of frame along a path. -/
lemma covAt_change {H : X d → Mat d} {u : X d} {L : ℝ → Mat d}
    (hd : (L t).det ≠ 0)
    (hL : HasDerivWithinAt L ((L t).mm (conn G x v) - (conn H y u).mm (L t)) I t) :
    CovAt G x v A w I t ↔
      CovAt H y u (fun s => (L s).mv (A s)) ((L t).mv w) I t := /-impl-/ by
  exact Change.iff (L := L) ⟨hd, hL⟩ A w

variable {F : X d → X d}

-- begin internal

private lemma change_jac (hf : CAt 2 F (q t)) (hd : (jac F (q t)).det ≠ 0)
    (hg : MetricAt 1 G (F (q t))) (hq : HasDerivWithinAt q v I t) :
    Change I t (fun s => jac F (q s)) (conn (pullMetric F G) (q t) v)
      (conn G (F (q t)) ((jac F (q t)).mv v)) := by
  refine ⟨hd, ?_⟩
  refine (PathEst.within_moves hq (Moves.of_diff (jac_reg hf).diff1)).congr_deriv ?_
  rw [conn_pull hf hd hg, add_sub_cancel_right]

-- end internal

lemma covAt_pull (hf : CAt 2 F (q t)) (hd : (jac F (q t)).det ≠ 0)
    (hg : MetricAt 1 G (F (q t))) (hq : HasDerivWithinAt q v I t) :
    CovAt (pullMetric F G) (q t) v A w I t ↔
      CovAt G (F (q t)) ((jac F (q t)).mv v)
        (fun s => (jac F (q s)).mv (A s)) ((jac F (q t)).mv w) I t := /-impl-/
  (change_jac hf hd hg hq).iff A w

lemma coAt_pull (hf : CAt 2 F (q t)) (hd : (jac F (q t)).det ≠ 0)
    (hg : MetricAt 1 G (F (q t))) (hq : HasDerivWithinAt q v I t) :
    CoAt (pullMetric F G) (q t) v A w I t ↔
      CoAt G (F (q t)) ((jac F (q t)).mv v)
        (fun s => (jac F (q s)).inv.tp.mv (A s)) ((jac F (q t)).inv.tp.mv w) I t := /-impl-/ by
  simpa only [neg_mv, sub_neg_eq_add, CoAt] using (change_jac hf hd hg hq).inv.tp.iff A w

end Coord

/-! ## Lie strain -/

variable {V : X d → X d} {I : Set ℝ} {t a : ℝ} {x p : ℝ → X d}

lemma Coord.covAt_nablaV {v : X d}
    (hx : HasDerivWithinAt x v I t) (hv : DifferentiableAt ℝ V (x t)) :
    CovAt G (x t) v (V ∘ x) ((nablaV G V (x t)).tp.mv v) I t := /-impl-/ by
  refine (hv.hasFDerivAt.comp_hasDerivWithinAt t hx).congr_deriv ?_
  funext i
  rw [← jac_mv]
  simp only [Pi.sub_apply, Function.comp_apply, mv, jac_apply, tp, nablaV, conn]
  tens_ring

lemma lie_bil_self {x : X d} (hg : MetricAt 1 G x) (V : X d → X d) (v : X d) :
    (lie V G x).bil v v = 2 * ((G x).mv v ⬝ᵥ (nablaV G V x).tp.mv v) := /-impl-/ by
  simp only [bil_eq_dot, mv, dotProduct, tp_apply, lie_nablaV hg]
  tens_ring [hg.symm.self_of_nhds]

lemma Coord.HamAt.pair (h : HamAt G x p a I t) (hg : MetricAt 1 G (x t))
    (hv : DifferentiableAt ℝ V (x t)) :
    let v := (G (x t)).inv.mv (p t)
    HasDerivWithinAt (fun r => p r ⬝ᵥ V (x r)) (a * (lie V G (x t)).bil v v / 2) I t := /-impl-/ by
  dsimp only
  refine (h.momentum.dot (covAt_nablaV h.deriv hv)).congr_deriv ?_
  rw [zero_dotProduct, mv_smul, dotProduct_smul, smul_eq_mul, lie_bil_self hg, mv_inv_mv hg.det]
  ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
