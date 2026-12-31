module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Curvature conventions

Algebra converting between WCart frame components and Cartan curvature
of the regular action. And the time reversal rule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open CEFE Matrix WCart
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

/-- The linear frame-to-coordinate map on curvature represented as a
Lorentz algebra valued two-form. -/
@[expose] def lower (m : Mat 4 4) (F : Two LorAlg) : T4 4 :=
  lowerR m (pull₂ m F)

theorem lower_injective {m : Mat 4 4} (h : m.det ≠ 0) :
    Function.Injective (lower m) := by
  intro F F' e
  unfold lower at e
  have f := congrArg (fun x => pull₂ m⁻¹ (raiseD m x)) e
  simpa only [raiseD_lowerR h, ← pull₂_mul, mul_nonsing_inv _ h.isUnit, pull₂_one] using f

private theorem mat_biv (A : LorAlg) (i j : Fin 4) :
    (eta 4 * A.mat) i j = biv (-A.1) (-A.2) i j := by
  rw [eta, diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    first | exact mul_zero _ | exact one_mul _ | exact neg_one_mul _ |
      exact (one_mul _).trans (neg_neg _).symm

private theorem lower_one (E B : Mat 3 3) :
    lowerR 1 (packEye E B) = WCart.pack E B := by
  funext i j k l
  rw [lowerR, pull_one, mat_biv, WCart.pack]
  refine congrArg₂ (fun a b => biv a b i j) ?_ ?_ <;>
    funext p <;> fin_cases k <;> fin_cases l <;>
    first | exact neg_neg _ | exact neg_zero | exact congrArg Neg.neg (neg_neg _) | rfl

theorem lower_eq (m : Mat 4 4) (F : Two LorAlg) :
    lower m F = WCart.pull m (lowerR 1 F) := by
  funext i j k l
  have e (A : LorAlg) : A.mat = LorAlg.matCL A := rfl
  rw [lower, lowerR, pull₂_get, e]
  unfold WCart.pull
  simp only [lowerR, pull_one, e, sum4_eq, map_sum, map_smul]
  rw [SmoothBranching.pull, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, transpose_apply]
  iterate 5 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem lower_packEye (m : Mat 4 4) (E B : Mat 3 3) :
    lower m (packEye E B) = WCart.pull m (WCart.pack E B) := by
  rw [lower_eq, lower_one]

theorem lower_disk (x : V 4) (E B : Mat 3 3) :
    lower (Hyp.coframe x) (packEye E B) = WCart.disk x (WCart.pack E B) := by
  rw [lower_packEye, WCart.disk]
  rfl

theorem lower_add (m : Mat 4 4) (F G : Two LorAlg) :
    lower m (F + G) = lower m F + lower m G := by
  funext i j k l
  have e (a b : Fin 4) : (F + G).get a b = F.get a b + G.get a b := by
    fin_cases a <;> fin_cases b <;> first | rfl | exact (add_zero _).symm | exact neg_add _ _
  simp only [lower_eq, WCart.pull, lowerR, pull_one, e, LorAlg.mat_add,
    Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]

theorem lower_sum {ι : Type} (m : Mat 4 4) (s : Finset ι) (f : ι → Two LorAlg) :
    lower m (∑ i ∈ s, f i) = ∑ i ∈ s, lower m (f i) := by
  let h : Two LorAlg →+ T4 4 :=
    { toFun := lower m
      map_zero' := by simpa using lower_add m 0 0
      map_add' := lower_add m }
  exact map_sum h f s

/-! ## Time reflection -/

private def sign (i : Fin 4) : ℂ := if i = 0 then -1 else 1

private theorem biv_sign {a b a' b' : Fin 3 → ℂ} (c : ℂ)
    (ha : ∀ p, a' p = -c * a p) (hb : ∀ p, b' p = c * b p) (i j : Fin 4) :
    biv a' b' i j = sign i * sign j * c * biv a b i j := by
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [biv, Fin.cases_zero, Fin.cases_succ, sign, Fin.succ_ne_zero, ↓reduceIte, ha, hb] <;>
    (try split_ifs) <;> ring

private theorem pack_sign (E B : CM 3) (i j k l : Fin 4) :
    WCart.pack E (-B) i j k l =
    sign i * sign j * (sign k * sign l) * WCart.pack E B i j k l := by
  unfold WCart.pack
  refine biv_sign _ ?_ ?_ i j
  · intro p
    simpa only [mul_neg_one] using
      biv_sign (a' := E p) (b' := (-B) p) (a := E p) (b := B p) (-1)
        (fun _ => by simp) (fun _ => by simp) k l
  · intro p
    simpa only [mul_one] using
      biv_sign (a' := (-B) p) (b' := -E p) (a := B p) (b := -E p) 1
        (fun _ => by simp) (fun _ => by simp) k l

private theorem coframe_time (x : V 4) :
    Hyp.coframe (eta 4 *ᵥ x) = Hyp.coframe x := by
  have e : Collar.tail (eta 4 *ᵥ x) = Collar.tail x := by
    funext i
    simp [Collar.tail, eta_mulVec_apply]
  simp only [Hyp.coframe, Hyp.axes, Collar.z, e]

private theorem sign_eq {x : V 4} {i j : Fin 4} (h : Hyp.coframe x i j ≠ 0) :
    sign i = sign j := by
  induction i using Fin.cases <;> induction j using Fin.cases
  · rfl
  · exact False.elim (h rfl)
  · exact False.elim (h rfl)
  · simp [sign]

theorem pullFour_disk (x : V 4) (E B : CM 3) :
    Ext.EE.pullFour ((eta 4).map Complex.ofReal)
        (WCart.disk (eta 4 *ᵥ x) (WCart.pack E B)) =
    WCart.disk x (WCart.pack E (-B)) := by
  have e (a b : Fin 4) : ((eta 4).map Complex.ofReal) a b =
      if a = b then sign b else 0 := by
    simp only [map_apply, eta_apply, sign]
    by_cases h : a = b
    · subst a
      by_cases hb : b = 0 <;> simp [hb]
    · simp [h]
  funext i j k l
  have d (W : WCart.R4 ℂ) :
      Ext.EE.pullFour ((eta 4).map Complex.ofReal) W i j k l =
      sign i * sign j * sign k * sign l * W i j k l := by
    simp only [Ext.EE.pullFour, e, mul_ite, ite_mul, mul_zero, zero_mul]
    simp
  rw [d]
  simp only [WCart.disk, WCart.pull, coframe_time, Finset.mul_sum, pack_sign, map_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases ha : Hyp.coframe x a i = 0
  · simp [ha]
  by_cases hb : Hyp.coframe x b j = 0
  · simp [hb]
  by_cases hc : Hyp.coframe x c k = 0
  · simp [hc]
  by_cases hd : Hyp.coframe x d l = 0
  · simp [hd]
  rw [sign_eq ha, sign_eq hb, sign_eq hc, sign_eq hd]
  ring

section
variable {F : Type} [Field F] [Algebra ℝ F]
variable (g : ℂ →ₗ[ℝ] F)

/-- Real-linear changes of coefficients. -/
private theorem biv_map {a b : V3 ℂ} {a' b' : V3 F}
    (ha : ∀ p, g (a p) = a' p) (hb : ∀ p, g (b p) = b' p) (i j : Fin 4) :
    g (biv a b i j) = biv a' b' i j := by
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [biv, Fin.cases_zero, Fin.cases_succ, apply_ite g, map_neg, map_zero, ha, hb]

theorem pack_map (E B : CM 3) (i j k l : Fin 4) :
    g (WCart.pack E B i j k l) = WCart.pack (E.map g) (B.map g) i j k l := by
  unfold WCart.pack
  apply biv_map <;> intro p <;> apply biv_map <;> intro q <;> first | rfl | exact map_neg g _

theorem disk_map (x : V 4) (E B : CM 3) (i j k l : Fin 4) :
    g (WCart.disk x (WCart.pack E B) i j k l) =
    WCart.disk x (WCart.pack (E.map g) (B.map g)) i j k l := by
  unfold WCart.disk WCart.pull
  simp only [Matrix.map_apply, map_sum, ← map_mul, ← Algebra.smul_def, map_smul, pack_map]

end

/-! ## Time reversal on linearized curvature -/

open scoped ContDiff
open Cal Wave Wave.WStable Ext.EE

private def backTime : V 4 →L[ℝ] V 4 :=
  (Matrix.toLin' (eta 4)).toContinuousLinearMap

private theorem back_time (x : V 4) : backTime x 0 = -(x 0) := by
  change (eta 4 *ᵥ x) 0 = _
  simp [eta_mulVec_apply]

private theorem back_space (x : V 4) : sp (backTime x) = sp x := by
  funext i
  change (eta 4 *ᵥ x) i.succ = x i.succ
  simp [eta_mulVec_apply]

private theorem z_back (x : V 4) : defZ (backTime x) = defZ x := by
  simp [defZ, back_space]

private theorem nice_back (x : V 4) : niceV backTime x :=
  niceV_real.mpr (.of_contDiff backTime.contDiff)

private theorem jac_back (x : V 4) : Cal.Jac backTime x = eta 4 := by
  ext i j
  rw [Cal.Jac, of_apply, ← (nice_back _).fderiv_D, backTime.fderiv]
  change (eta 4 *ᵥ Pi.single j 1) i = _
  simp

private theorem chart_back (x : V 4) : Spot.IsChartAt backTime x := by
  refine ⟨nice_back x, ?_⟩
  rw [jac_back]
  have e := eta_mul_eta 4
  intro h
  simpa [h] using congrArg Matrix.det e

private theorem Spot_pull (v : Pert) : Spot.pull backTime v = revTime v := by
  funext x
  rw [Spot.pull, Spot.jac, jac_back]
  rfl

private abbrev baseC (x : V 4) := (bg x).map (algebraMap ℝ ℂ)

theorem metric_bg (x : V 4) : Spot.IsMetricAt bg x :=
  ⟨niceM_real.mpr (.of_contDiff (contDiff_bg _)),
   Filter.Eventually.of_forall (fun x => (sliced_bg x).isSymm), (sliced_bg x).det_ne⟩

private theorem metric_baseC (x : V 4) : Spot.IsMetricAt baseC x := by
  refine ⟨?_, Filter.Eventually.of_forall ?_, ?_⟩
  · intro i j
    exact SmoothNear.of_contDiff (Complex.ofRealCLM.contDiff.comp
      (contDiff_pi.mp (contDiff_pi.mp (contDiff_bg ∞) i) j))
  · intro y
    ext i j
    exact congrArg Complex.ofReal ((sliced_bg y).isSymm.apply _ _)
  · exact ((algebraMap ℝ ℂ).map_det _).symm.trans_ne ((map_ne_zero _).mpr (metric_bg x).det_ne)

private theorem Spot_base : Spot.pull backTime baseC = baseC := by
  have e (x : V 4) : (eta 4)ᵀ * bg (backTime x) * eta 4 = bg x := by
    simp only [bg, back_space, eta, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> ring
  funext x
  rw [Spot.pull, Spot.jac, jac_back]
  unfold baseC
  rw [Ext.EE.pull, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, e]

theorem linWeyl_revTime [Ext.EE.Theory] (x : V 4) {v : Pert}
    (h : Spot.IsSymmAt v (eta 4 *ᵥ x)) :
    Spot.linWeyl (FG.base ℂ) (revTime v) x =
      pullFour ((eta 4).map Complex.ofReal)
        (Spot.linWeyl (FG.base ℂ) v (eta 4 *ᵥ x)) := by
  have e := (chart_back x).linWeyl_pull (metric_baseC _) h
  rw [Spot_base, Spot_pull, Spot.jac, jac_back] at e
  exact e

private theorem show_back (x : V 4) :
    ESU.stereo.symm (backTime x) =
    (-(ESU.stereo.symm x).1, (ESU.stereo.symm x).2) := by
  rw [ESU.stereo_symm, ESU.stereo_symm, back_time]
  rw [show space (backTime x) = space x from back_space x]

private theorem pullFour_smul (m : CM 4) (c : ℝ) (W : WCart.R4 ℂ) :
    pullFour m (c • W) = c • pullFour m W := by
  funext i j k l
  simp only [pullFour, Pi.smul_apply, Finset.smul_sum, mul_smul_comm]

/-! ## Free mode Weyl curvature -/

variable [TT.Theory] [OscAPI]

omit [TT.Theory] in
private theorem data_neg (i : GMode) : (Tone.data (.neg, i)).State := by
  refine ⟨i.state_fock, ?_⟩
  change Grav.State (star 0)
  rw [star_zero]
  exact ⟨rapid_zero, fun _ _ => (mul_zero _).symm⟩

omit [TT.Theory] in
theorem data_state (i : Tone) : i.data.State := by
  rcases i with ⟨s,i⟩
  cases s
  · change (Tone.flip (.neg, i)).data.State
    rw [Tone.data_flip]
    exact (data_neg i).flip
  · exact data_neg i

omit [OscAPI] in
private theorem weyl_neg (i : GMode) (q : ESU) :
    (Tone.data (.neg, i)).weyl q =
      WCart.pack (TT.electric (graviton i.fock) q) (TT.magnetic (graviton i.fock) q) := by
  have e : (Tone.data (.neg, i)).field = graviton i.fock := by
    funext x
    simp [Tone.data, GravPair.field, Grav.polar, TT.Theory.graviton_zero, TT.flip, TT.mirrorPoint]
  rw [GravPair.weyl, e]
  rfl

theorem weyl_data (i : Tone) (p : ESU) :
    i.data.weyl (-p.1, p.2) = WCart.pack (eyeEl i p) (-eyeMag i p) := by
  rw [eyeMag, neg_neg]
  rcases i with ⟨s,i⟩
  cases s
  · change (Tone.flip (.neg, i)).data.weyl _ = _
    rw [Tone.data_flip, TT.Theory.weyl_flip (data_neg i), Pi.star_apply, weyl_neg]
    funext a b c d
    exact pack_map Complex.conjCLE.toLinearMap _ _ a b c d
  · exact weyl_neg ..

variable [Theory] [SecMetric]

theorem light_weyl_of_med (i : Tone)
    (hs : ∀ x, Spot.IsSymmAt (med1 i.data) x)
    (hw : ∀ x ∈ tube, Spot.linWeyl (FG.base ℂ) (med1 i.data) x =
      defZ x • WCart.disk x (i.data.weyl (ESU.stereo.symm x)))
    {x : V 4} (hz : 0 ≤ defZ x) :
    Spot.linWeyl (FG.base ℂ) i.light x =
      defZ x • WCart.disk x
        (WCart.pack (eyeEl i (ESU.stereo.symm x)) (eyeMag i (ESU.stereo.symm x))) := by
  have e : eta 4 *ᵥ x ∈ tube := defZ_nonneg.mp ((z_back x).symm ▸ hz)
  have hb : ESU.stereo.symm (eta 4 *ᵥ x) = _ := show_back x
  have ht : defZ (eta 4 *ᵥ x) = defZ x := z_back x
  rw [Tone.light, linWeyl_revTime x (hs _), hw _ e,
    pullFour_smul, hb, weyl_data, pullFour_disk, neg_neg, ht]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
