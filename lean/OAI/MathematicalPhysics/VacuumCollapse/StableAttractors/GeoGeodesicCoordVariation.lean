module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Variation formulas in coordinates

Covariant derivative `D` along maps: along curves, torsion-free,
commutator curvature formula, metric compatibility. Also versions
for varying curves where we can't assume C² dependence on parameters;
`covAt_D` is used in the Jacobi system for ray variations.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

namespace Coord
open Extensions

open _root_.Function Set _root_.Filter Topology

variable {d : ℕ} {G : X d → Mat d}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional covariant derivative along a map. -/
def D (G : X d → Mat d) (x : E → X d) (v : E) (Y : E → X d) (p : E) : X d :=
  fderiv ℝ Y p v + (conn G (x p) (fderiv ℝ x p v)).mv (Y p)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.fderiv_conn {x : X d} (h : MetricAt 2 G x) (v y w : X d) :
    fderiv ℝ (uncurry (conn G)) (x, v) (y, w) =
      fderiv ℝ (fun z => conn G z v) x y + conn G x w := /-impl-/ by
  let L : X d →L[ℝ] Mat d := LinearMap.toContinuousLinearMap
    { toFun := conn G x
      map_add' := conn_add G x
      map_smul' := fun a v => conn_smul G x v a }
  rw [fderiv_uncurry (conn_reg h v).diff1]
  exact congrArg (_ + ·) (L.hasFDerivAt.fderiv_apply w)

open Mat

-- begin internal

private lemma c_conn {k : ℕ∞} {p : E} {x v : E → X d}
    (hx : CAt k x p) (hv : CAt k v p) (hg : MetricAt (k+1) G (x p)) :
    CAt k (fun q => conn G (x q) (v q)) p :=
  ContDiffAt.comp (f := fun q => (x q, v q)) _ (conn_reg hg (v p)) (hx.prodMk hv)

private lemma m_conn {p w : E} {x v : E → X d} {a b a' b' : X d}
    (hx : Moves x p w a a') (hv : Moves v p w b b') (hg : MetricAt 2 G a) :
    Moves (fun q => conn G (x q) (v q)) p w (conn G a b)
      (fderiv ℝ (fun z => conn G z b) a a' + conn G a b') := by
  rw [← fderiv_conn hg]
  exact (hx.pair hv).trans (Moves.of_diff (conn_reg hg b).diff1)

-- end internal

section
open scoped Est

variable {x Y : E → X d} {p : E}

set_option linter.unusedVariables false in -- hx for API
lemma D_along (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ Y p)
    {I : Set ℝ} {f : ℝ → E} {v : E} {t : ℝ}
    (hf : HasDerivWithinAt f v I t) (he : f t = p) :
    CovAt G (x p) (fderiv ℝ x p v) (Y ∘ f) (D G x v Y p) I t := /-impl-/ by
  subst p
  unfold CovAt D
  rw [comp_apply, add_sub_cancel_right]
  exact hy.hasFDerivAt.comp_hasDerivWithinAt t hf

lemma D_reg {k : ℕ∞} (hx : CAt (k+1) x p) (hy : CAt (k+1) Y p)
    (hg : MetricAt (k+1) G (x p)) (v : E) :
    CAt k (D G x v Y) p := /-impl-/ by
  have dx : CAt k (fun p => fderiv ℝ x p v) p := by est
  have dy : CAt k (fun p => fderiv ℝ Y p v) p := by est
  exact dy.add ((c_conn (hx.lower le_self_add) dx hg).mv (hy.lower le_self_add))

-- begin internal

private lemma m₂ (hx : CAt 2 x p) (v w : E) :
    Moves (fun q => fderiv ℝ x q w) p v (fderiv ℝ x p w)
      (fderiv ℝ (fderiv ℝ x) p v w) := by
  simpa using (Moves.of_diff (v := v) (hx.fderiv_c le_rfl).diff1).clm_apply (.const _ _ w)

private lemma symm₂ (hx : CAt 2 x p) (v w : E) :
    fderiv ℝ (fderiv ℝ x) p v w = fderiv ℝ (fderiv ℝ x) p w v :=
  hx.isSymmSndFDerivAt (by simp) v w

-- end internal

lemma D_symm (hx : CAt 2 x p) (hg : MetricAt 1 G (x p)) (v w : E) :
    D G x v (fun p => fderiv ℝ x p w) p = D G x w (fun p => fderiv ℝ x p v) p := /-impl-/ by
  unfold D
  rw [(m₂ hx _ _).velocity, (m₂ hx _ _).velocity, conn_symm hg, symm₂ hx]

lemma D_comm (hx : CAt 2 x p) (hy : CAt 2 Y p)
    (hg : MetricAt 2 G (x p)) (v w : E) :
    D G x v (D G x w Y) p - D G x w (D G x v Y) p =
      (curvOp G (x p) (fderiv ℝ x p v) (fderiv ℝ x p w)).mv (Y p) := /-impl-/ by
  have m (a b : E) := ((m₂ hy a b).add (PathEst.moves_mv
    (m_conn (Moves.of_diff (hx.diff (by decide))) (m₂ hx a b) hg)
    (Moves.of_diff (hy.diff (by decide))))).velocity
  unfold D
  rw [m v w, m w v, symm₂ hx v w, symm₂ hy v w, curvOp_eq hg]
  simp only [sub_mv, add_mv, mm_mv, mv_add]
  abel

lemma D_bil {Z : E → X d} (hx : DifferentiableAt ℝ x p)
    (hy : DifferentiableAt ℝ Y p) (hz : DifferentiableAt ℝ Z p)
    (hg : MetricAt 1 G (x p)) (v : E) :
    fderiv ℝ (fun p => (G (x p)).bil (Y p) (Z p)) p v =
      (G (x p)).bil (D G x v Y p) (Z p) + (G (x p)).bil (Y p) (D G x v Z p) := /-impl-/ by
  have m := PathEst.moves_bil ((Moves.of_diff (v := v) hx).trans (.of_diff hg.reg.diff1))
    (Moves.of_diff hy) (Moves.of_diff hz)
  rw [m.velocity, metric_compat hg, D, D, add_bil, bil_add_left, bil_add_right]
  simp only [bil_eq_dot, mm_mv, dot_tp_mv]
  rw [dotProduct_comm ((G _).mv _) _]
  ring

lemma D_orthogonal (hg : MetricAt 1 G (x p))
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ Y p)
    {c : ℝ} (hc : ∀ᶠ q in 𝓝 p, (G (x q)).bil (Y q) (Y q) = c) (v : E) :
    (G (x p)).bil (Y p) (D G x v Y p) = 0 := /-impl-/ by
  change (fun q => (G (x q)).bil (Y q) (Y q)) =ᶠ[𝓝 p] fun _ => c at hc
  have e := D_bil hx hy hy hg v
  rw [hc.fderiv_eq, fderiv_const_apply, zero_apply, hg.isMetric.symm.bil] at e
  linarith only [e]

end

/-! ### Differentiating along an ODE family

Versions requiring only one derivative and the time-directional equation.
-/

variable {x v Y W : ℝ → E → X d} {t : ℝ} {a : E}

lemma deriv_var (hx : CAt 1 (uncurry x) (t, a)) (hv : CAt 1 (uncurry v) (t, a))
    (h : ∀ᶠ q in 𝓝 (t, a), HasDerivAt (fun s => x s q.2) (v q.1 q.2) q.1)
    (w : E) :
    HasDerivAt (fun s => fderiv ℝ (x s) a w) (fderiv ℝ (v t) a w) t := /-impl-/ by
  have m := Ode.hasDerivAt_fderiv (joint_of_contDiffAt hx) (joint_of_contDiffAt hv) h
  simpa using m.clm_apply (hasDerivAt_const t w)

lemma covAt_variation (hg : MetricAt 1 G (x t a))
    (hx : CAt 1 (uncurry x) (t, a)) (hv : CAt 1 (uncurry v) (t, a))
    (h : ∀ᶠ q in 𝓝 (t, a), HasDerivAt (fun s => x s q.2) (v q.1 q.2) q.1)
    (w : E) :
    CovAt G (x t a) (v t a) (fun s => fderiv ℝ (x s) a w)
      (D G (x t) w (v t) a) univ t := /-impl-/ by
  unfold CovAt D
  rw [conn_symm hg, add_sub_cancel_right]
  exact (deriv_var hx hv h w).hasDerivWithinAt

lemma covAt_D (hg : MetricAt 2 G (x t a))
    (hx : CAt 1 (uncurry x) (t, a)) (hv : CAt 1 (uncurry v) (t, a))
    (hy : CAt 1 (uncurry Y) (t, a)) (hw : CAt 1 (uncurry W) (t, a))
    (h : ∀ᶠ q in 𝓝 (t, a), HasDerivAt (fun s => x s q.2) (v q.1 q.2) q.1)
    (hc : ∀ᶠ q in 𝓝 (t, a), CovAt G (x q.1 q.2) (v q.1 q.2)
      (fun s => Y s q.2) (W q.1 q.2) univ q.1)
    (w : E) :
    CovAt G (x t a) (v t a) (fun s => D G (x s) w (Y s) a)
      (D G (x t) w (W t) a +
        (curvOp G (x t a) (v t a) (fderiv ℝ (x t) a w)).mv (Y t a)) univ t := /-impl-/ by
  let Z s b := W s b - (conn G (x s b) (v s b)).mv (Y s b)
  have rz : CAt 1 (uncurry Z) (t, a) :=
    hw.sub ((c_conn hx hv hg).mv hy)
  have dy : HasDerivWithinAt (fun s => fderiv ℝ (Y s) a w)
      (fderiv ℝ (Z t) a w) univ t :=
    (deriv_var hy rz (hc.mono fun _ hz => hasDerivWithinAt_univ.mp hz) w).hasDerivWithinAt
  have move (f : ℝ → E → X d) (hf : CAt 1 (uncurry f) (t, a)) :=
    Moves.of_diff (v := w) (f := f t) hf.right.diff1
  have mz := (move W hw).sub (PathEst.moves_mv (m_conn (move x hx) (move v hv) hg) (move Y hy))
  unfold Z at dy
  rw [mz.velocity] at dy
  have dx := h.self_of_nhds.prodMk (deriv_var hx hv h w)
  have dc := PathEst.within_moves (I := univ) dx.hasDerivWithinAt
    (m_conn (Moves.id _ _).fst (Moves.id _ _).snd hg)
  unfold CovAt D
  refine (dy.add (PathEst.within_mv dc hc.self_of_nhds)).congr_deriv ?_
  rw [curvOp_eq hg]
  simp only [sub_mv, add_mv, mm_mv, mv_sub, mv_add]
  abel

end Coord

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
