module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGraph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight

/-!
# High pass cutoffs for the wave fields

The reversal front errors are tested to higher accuracy in
the high frequencies (ADS Y setup). We need, among other things,
that the cutoffs are bounded on X.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

open Ultra RM Micro

namespace Years

variable {I J : Type}

/-! ## Spectral bounds -/

section
variable [Period] {r : ℝ}

omit [Period] in
private theorem stop_zero {l : ℝ} (hr : 0 < r) (h : l ≤ r) :
    (Real.smoothTransition (l / r - 1) : ℂ) = 0 := by
  rw [Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one hr).mpr h)), Complex.ofReal_zero]

theorem hicut_zero (hr : 0 < r) (x : CField I) {k} (h : lam k.1 ≤ r) :
    hicut r x k = 0 := by
  rw [hicut_apply, stop_zero hr h, zero_mul]

theorem hicut_one (hr : 0 < r) (x : CField I) {k} (h : 2 * r ≤ lam k.1) :
    hicut r x k = x k := by
  have hlo : 1 ≤ lam k.1 / r - 1 := by linarith only [(le_div_iff₀ hr).mpr h]
  rw [hicut_apply, Real.smoothTransition.one_of_one_le hlo, Complex.ofReal_one, one_mul]

theorem hicut_nested {r' : ℝ} (hr : 0 < r') (hr' : 2 * r' ≤ r)
    (x : CField I) : hicut r (hicut r' x) = hicut r x := by
  funext k
  rcases le_total (lam k.1) r with hk | hk
  · have hr₀ := lt_of_lt_of_le (mul_pos zero_lt_two hr) hr'
    rw [hicut_zero hr₀ _ hk, hicut_zero hr₀ _ hk]
  · rw [hicut_apply, hicut_one hr x (hr'.trans hk), hicut_apply]

theorem mbd_hicut_gain (hr : 0 < r) {s t : ℝ} (ht : t ≤ s) :
    MBd (full s) (full t) (hicut (I := I) r) (r ^ (t - s)) := by
  refine MBd.diag (Real.rpow_nonneg hr.le _) fun i => ?_
  have hl := lam_pos i.1
  rw [full_apply, full_apply]
  rcases le_total (lam i.1) r with hk | hk
  · rw [stop_zero hr hk, norm_zero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hl.le _)
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    apply (mul_le_of_le_one_right (Real.rpow_nonneg hl.le _)
      (Real.smoothTransition.le_one _)).trans
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hl _), ← Real.rpow_sub hl]
    exact Real.rpow_le_rpow_of_nonpos hr hk (sub_nonpos.mpr ht)

theorem mbd_hicut_one (hr : 0 < r) :
    MBd (full 1) 1 (hicut (I := I) r) r⁻¹ := by
  simpa only [SobWt.zero, zero_sub, Real.rpow_neg hr.le, Real.rpow_one] using
    mbd_hicut_gain (I := I) hr zero_le_one

theorem rowFin_hicut (r) : (hicut (I := I) r).RowFin := .diag _

theorem colFin_hicut (r) : (hicut (I := I) r).ColFin := .diag _

theorem dag_hicut (r) : (hicut (I := I) r)† = hicut r := by
  rw [hicut, MatOp.dag_diag]
  exact congrArg MatOp.diag (funext fun _ => Complex.conj_ofReal _)

theorem comm_hicut (r) {T : COp I J} (h : ∀ q p, T.get q p ≠ 0 → lam q.1 = lam p.1) :
    T ⊚ hicut r = hicut r ⊚ T := by
  ext q p
  rw [hicut, hicut, MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases ht : T.get q p = 0
  · rw [ht, mul_zero, zero_mul]
  · rw [h q p ht, mul_comm]

theorem comm_hicut_ap (r) {T : COp I J} (h : ∀ q p, T.get q p ≠ 0 → lam q.1 = lam p.1)
    (x : CField I) : T (hicut r x) = hicut r (T x) := by
  rw [← (rowFin_hicut _).mul_ap, ← comm_hicut r h, hicut, MatOp.mul_diag_ap]

theorem cjoint_mul_hicut [JointAPI] (r f) :
    cjoint f ⊚ hicut r = hicut r ⊚ cjoint f := by
  apply comm_hicut
  intro q p h
  obtain ⟨ht, _, hd, _⟩ := cjoint_support f h
  exact lam_congr ht hd

end

end Years

namespace RM
open Years

variable [Period] [JointAPI] {x : Wave}

theorem InCone.map_hicut {w} (hx : InCone w x) (r) : InCone w (hicut r x) :=
  hx.map (rowFin_hicut r) (by rw [coneCut, spectralCut, csp_eq]; apply cjoint_mul_hicut)

theorem IsTT.map_hicut (hx : IsTT x) (r) : IsTT (hicut r x) :=
  hx.map (rowFin_hicut r) (by rw [projectTT_eq]; apply cjoint_mul_hicut)

end RM

namespace Years
open scoped Extensions.Matrix

/-! ## X bounds -/

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open Action
sb_fix_matrix

variable [SpectralAPI] {r : Hy ℝ}

theorem principal_hicut [HPeriod] {I : Type} [Fintype I] [DecidableEq I]
    (hr : Ev (0 < r)) :
    Principal .base 1 0 (hicut (I := I) r)
      (fun _ p => (Real.smoothTransition (Real.sqrt (p ⬝ᵥ p) / r - 1) : ℂ) • 1) := by
  have hf : ContDiff ℝ ∞ (fun x => (Real.smoothTransition (x - 1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hc : ∀ x : ℝ, 2 < x → (Real.smoothTransition (x - 1) : ℂ) = 1 := by
    intro x hx
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hx]), Complex.ofReal_one]
  simpa only [Real.rpow_zero, one_smul, hicut] using principal_lam (I := I) hf ⟨1, 2, hc⟩ 0 hr

variable [Request] [Design] [Scene] [Kit] [GraphAPI]

theorem steady_hicut (hr : Ev (0 < r)) : Steady .base 1 (hicut r) := by
  classical
  refine .of_principal (principal_hicut hr) (.of_forall ?_)
  intro _ q p _ i j hij
  have hn : i ≠ j := fun h => hij (congrArg Prod.fst h)
  rw [Matrix.smul_apply, Matrix.one_apply_ne hn, smul_zero]

end Years

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
