module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra.Basis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomSymbols
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Exact frequency identities, normalization and collinear vanishings

In polarizations, near opposition, the term of the action cubic
obtained by varying the solder has a normalization tied to the
Hermitian Hessian. See ADS Xflat. We set up some of that algebra
and derive exact identities at opposition. For the exchange
response, we use the action pencil's tie cancellation; at this stage
we treat strictly non-null beat covectors. We also treat general
triples of polarizations and derive quadratic collinear vanishing.

* `readLow_turn`: covariance of the current.
* `gram_compact`: smooth symbol (the Gram matrix).
* `Sane.tieFiber`: compression identities at a root, opposition
  test, frequency reversals for the response.
* `Sane.reducer`, `Sane.cancel_off`: ingredients of response algebra.
* `Sane.coupling_root`: transversality in the sheet coupling.
* `Collinear.full`: quadratic collinear null cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith Ultra.Grow

open Ultra RM Action Matrix _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open WGeo.Ray

attribute [local instance] makeTieSym

/-! ## Reflection in the frequency origin -/

section Bar

variable {I K L : Type} [Swap I] [Swap K] [Swap L]

def bar (v : I → ℂ) : I → ℂ := fun i => star (v (Swap.rev i))

theorem bar_smul (r : ℝ) (v : I → ℂ) : bar (r • v) = r • bar v :=
  funext fun i => star_smul r (v (Swap.rev i))

theorem bar_sub (u v : I → ℂ) : bar (u - v) = bar u - bar v :=
  funext fun _ => star_sub ..

theorem bar_dag (A : Matrix I K ℂ) :
    barFiber Aᴴ = (barFiber A)ᴴ := rfl

theorem bar_sm (r : ℝ) (A : Matrix I K ℂ) : barFiber (r • A) = r • barFiber A :=
  Matrix.ext fun i j => star_smul r (A (Swap.rev i) (Swap.rev j))

theorem sum_swap [Fintype I] (f : I → ℂ) : ∑ i, f i = ∑ i, f (Swap.rev i) :=
  (Equiv.sum_comp (Function.Involutive.toPerm _ Swap.involutive) f).symm

variable [Fintype K]

theorem bar_dot (u v : K → ℂ) : star (u ⬝ᵥ v) = bar u ⬝ᵥ bar v := by
  rw [dotProduct, star_sum, sum_swap]
  exact Finset.sum_congr rfl fun _ _ => star_mul' ..

theorem bar_mv (A : Matrix I K ℂ) (v : K → ℂ) : bar (A *ᵥ v) = barFiber A *ᵥ bar v :=
  funext fun _ => bar_dot ..

theorem bar_mul (A : Matrix I K ℂ) (B : Matrix K L ℂ) :
    barFiber (A * B) = barFiber A * barFiber B :=
  Matrix.ext fun _ _ => bar_dot ..

end Bar

theorem space_neg (x : V 4) : space (-x) = -space x := rfl
theorem space_smul (t : ℝ) (x : V 4) : space (t • x) = t • space x := rfl
theorem space_sub (x y : V 4) : space (x - y) = space x - space y := rfl

theorem complement_neg (e : Mat 4 4) (ζ : V 4) (s : Sense) :
    complement e (-ζ) s = complement e ζ (-s) := by
  simp only [complement, space_neg, rootCov_neg, Pi.neg_apply, Sense.neg_neg, Sense.val_neg]
  rarith

theorem C_neg (e : Mat 4 4) (ζ : V 4) :
    C e (-ζ) = barFiber (C e ζ) := by
  ext i j : 2
  by_cases h : i = j
  · subst j
    rw [C, diagonal_apply_eq, complement_neg, barFiber, of_apply, C, diagonal_apply_eq]
    exact (Complex.conj_ofReal _).symm
  rw [C, diagonal_apply_ne _ h, barFiber, of_apply, C,
    diagonal_apply_ne _ ((Function.Involutive.injective Swap.involutive).ne h), star_zero]

theorem gapVec_neg (ξ π : V 4) :
    gapVec (-ξ) π = -gapVec ξ π ∧ gapVec ξ (-π) = gapVec ξ π := by
  simp only [gapVec, dotProduct_neg, neg_dotProduct, neg_neg, neg_div, neg_smul,
    smul_neg, neg_sub_neg, neg_sub, and_self]

theorem angleVec_neg (ξ π : V 4) :
    angleVec (-ξ) π = -angleVec ξ π ∧ angleVec ξ (-π) = angleVec ξ π := by
  simp only [angleVec, spCoeff, space_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    neg_div, neg_smul, smul_neg, neg_sub_neg, neg_sub, and_self]

theorem seed_neg (a : ℝ) (ξ π : V 4) :
    seed a (-ξ) π = seed a ξ π ∧ seed a ξ (-π) = seed a ξ π := by
  simp only [seed, (gapVec_neg ξ π).1, (gapVec_neg ξ π).2, smul_neg, dotProduct_neg,
    neg_dotProduct, neg_neg, and_self]

theorem beatLift_neg (n : V 4) (v : V 3) : beatLift n (-v) = -beatLift n v := by
  rw [beatLift, beatLift, neg_dotProduct, vecT_neg]

theorem quadratic_neg (e : Mat 4 4) (ζ : V 4) :
    quadraticForm e (-ζ) = quadraticForm e ζ := by
  rw [quadraticForm, raised, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]; rfl

theorem readLow_real [Pencil.API] (e : Mat 4 4) (n : V 4) : bar (readLow e n) = readLow e n := by
  change star (readLow e n) = _
  rw [readLow, star_smul, star_trivial, Pencil.API.probe_real]

namespace Query

def negHigh (w : Query) := {w with π := -w.π}
def negLow (w : Query) := {w with ξ := -w.ξ}

variable [KitSym]

theorem ans_negHigh (w : Query) (hp : rad w.π = 1) : w.negHigh.ans = w.ans := by
  unfold ans negHigh
  simp only [high_neg]
  by_cases h : w.π 0 = 0
  · rw [(high_zero hp (.inl h)).self_of_nhds, zero_smul, zero_smul]
  simp only [l, inner, wavePart, D, r, Query.h, B, b, n, sheet_neg h, space_neg,
    rootRay_neg, (angleVec_neg ..).2, (seed_neg ..).2]

end Query

structure Reality [KitSym] (e : Mat 4 4) : Prop where
  u (q) {ζ} (hz : ζ ≠ 0) : symU q e (-ζ) = barFiber (symU q e ζ)
  v (q) {ζ} (hz : ζ ≠ 0) : symV q e (-ζ) = barFiber (symV q e ζ)
  negE (q) {ζ} (hz : ζ ≠ 0) : symE q e (-ζ) = barFiber (symE q e ζ)
  conn (q) {ζ} (hz : ζ ≠ 0) : symConn q e (-ζ) = barFiber (symConn q e ζ)

section

variable [KitSym]

theorem reality [KitSymOK] : ∀ᶠ e in 𝓝 1, Reality e := by
  filter_upwards [KitSymOK.u_equiv, KitSymOK.v_equiv, KitSymOK.e_equiv,
    KitSymOK.phase_equiv] with e hu hv he hc
  refine ⟨fun q ζ h => (hu q ζ h).1, fun q ζ h => (hv q ζ h).1, fun q ζ h => (he q ζ h).1, ?_⟩
  intro q ζ h
  rw [symConn, (hc q ζ h).1]; rfl

namespace Query

variable (w : Query)

theorem inner_negLow [Pencil.API] (hr : Reality w.e) (hne : w.b ≠ 0) :
    w.negLow.inner = bar w.inner := by
  have hb : w.negLow.b = -w.b := beatLift_neg ..
  have hd : w.negLow.D = w.D := by
    rw [D, D, B, B, hb]
    simp only [r, h, negLow, n, quadratic_neg, (angleVec_neg ..).1,
      neg_dotProduct, neg_sq, (seed_neg ..).1]
  simp only [inner, wavePart, coupling, J, hd, hb]
  simp only [negLow, n, hr.u _ hne, hr.negE _ hne, hr.conn _ hne, C_neg, bar_sub, bar_mv,
    bar_smul, bar_dag, readLow_real]

theorem ans_negLow [Pencil.API] (hr : Reality w.e) (hg : RootReg (solderMetric w.e))
    (hx : rad w.ξ = 1) (hp : rad w.π = 1) :
    w.negLow.ans = bar w.ans := by
  have hl : w.negLow.l = -w.l := neg_dotProduct ..
  rw [ans, ans, hl, low_neg, bar_smul, bar_smul]
  change high w.π • _ = _
  by_cases hu : space w.π = 0
  · rw [(high_zero hp (.inr hu)).self_of_nhds, zero_smul, zero_smul]
  by_cases hz : space w.ξ = 0
  · have hn : w.n 0 = 1 := hg.base.time_rootRay _ hu
    have : low w.l = 0 := (low_zero hn hx hz).self_of_nhds
    rw [this, zero_smul, zero_smul]
  have hb : w.b ≠ 0 := fun h => hz ((beatLift_space w.n _).symm.trans (congrArg space h))
  rw [w.inner_negLow hr hb]

end Query

variable {q : S3} {e : Mat 4 4} {ξ π : V 4}

theorem response_eq (q e a ξ π) :
    response q e a ξ π = (rad ξ)⁻¹ • (Query.mk q e a (dir ξ) (dir π)).ans := rfl

theorem reversal [Pencil.API] (hr : Reality e) (hg : RootReg (solderMetric e))
    (a : ℝ) (hx : ξ ≠ 0) (hp : π ≠ 0) :
    response q e a (-ξ) π = star (response q e a ξ π) := by
  rw [response_eq, response_eq, rad_neg, dir_neg, star_smul, star_trivial]
  exact congrArg _ ((Query.mk q e a (dir ξ) (dir π)).ans_negLow hr hg (rad_dir hx) (rad_dir hp))

theorem response_scale (q e a ξ) {r t : ℝ}
    (hp : π ≠ 0) (hr : 0 < r) (ht : t ≠ 0) :
    response q e a (r • ξ) (t • π) = r⁻¹ • response q e a ξ π := by
  rw [response_eq, response_eq, rad_smul, abs_of_pos hr, mul_inv, dir_smul hr, smul_smul]
  rcases lt_or_gt_of_ne ht with ht|ht
  · rw [← neg_neg t, neg_smul, dir_neg, dir_smul (neg_pos.mpr ht)]
    exact congrArg _ ((Query.mk q e a (dir ξ) (dir π)).ans_negHigh (rad_dir hp))
  rw [dir_smul ht]

theorem gram_eq (q e π) :
    rayGram q e π = (rad (space π) / 2) • (symV q e π * (symV q e π)ᴴ) := rfl

theorem gram_rev (hr : Reality e) (hp : π ≠ 0) : rayGram q e (-π) = barFiber (rayGram q e π) := by
  rw [gram_eq, gram_eq, space_neg, rad_neg, hr.v _ hp, bar_sm, bar_mul, bar_dag]

theorem gram_herm (q e π) : (rayGram q e π)ᴴ = rayGram q e π := by
  rw [gram_eq, conjTranspose_smul, star_trivial, conjTranspose_mul, conjTranspose_conjTranspose]

end

/-! ## Ray normalization -/

theorem smooth_metric : ContDiff ℝ ∞ solderMetric := by
  unfold solderMetric
  exact (contDiff_id.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_id

theorem metric_unity : solderMetric 1 = ESU.eta := by
  rw [solderMetric, transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem reg : ∀ᶠ e in 𝓝 (1 : Mat 4 4), RootReg (solderMetric e) := by
  filter_upwards [smooth_metric.continuous.continuousAt.eventually
    (metric_unity.symm ▸ eta_reg.eventually)] with e he
  apply he
  rw [solderMetric, transpose_mul, transpose_mul, transpose_transpose, eta_reg.symm,
    Matrix.mul_assoc]

theorem mdot_eta (x y : V 4) : CEFE.mdot x y = x ⬝ᵥ (ESU.eta *ᵥ y) := by
  have hm : ESU.eta *ᵥ y = vecT (-y 0) (space y) := by
    simpa only [vecT_space] using eta_vecT (y 0) (space y)
  rw [hm, dot_split, vecT_zero, space_vecT, mul_neg, dotProduct,
    Fin.sum_univ_three]
  rfl

theorem probe_var (e : Mat 4 4) (a : Ix.a) (n : V 4) :
    probe e n n a = ((n ⬝ᵥ (solderVar e (legDir a) *ᵥ n) / 2 : ℝ) : ℂ) := by
  rw [probe, mdot_eta, solderVar, add_mulVec, dotProduct_add]
  simp only [← mulVec_mulVec]
  have h (d : Mat 4 4) (x : V 4) : n ⬝ᵥ (dᵀ *ᵥ x) = (d *ᵥ n) ⬝ᵥ x := by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [h, h, swap_pair eta_reg.symm (legDir a *ᵥ n), add_self_div_two]

variable {e : Mat 4 4} {u : V 3}

theorem radial_rootRay (hg : RootReg (solderMetric e)) (s : Sense) (u : V 3) :
    rad (space (solderMetric e *ᵥ rootRay (solderMetric e) s u)) =
      |(rootVec (solderMetric e) s u 0)⁻¹| * rad u := by
  rw [rootRay_eq, mulVec_smul, hg.base.lower_rootVec, space_smul, space_rootCov, rad_smul]

theorem readScale_root (hg : RootReg (solderMetric e)) (s : Sense) (hu : u ≠ 0) :
    rad u * readScale e (rootRay (solderMetric e) s u) = s.val * rootVec (solderMetric e) s u 0 := by
  rw [readScale, radial_rootRay hg, _root_.mul_inv_rev, abs_inv, inv_inv,
    mul_inv_cancel_left₀ (rad_pos_iff.mpr hu).ne']
  rw [← abs_of_pos (hg.base.time_mul_pos s hu), abs_mul, Sense.abs_val, one_mul]

theorem root_read (hg : RootReg (solderMetric e)) (s : Sense) (hu : u ≠ 0) (a : Ix.a) :
    let v := rootVec (solderMetric e) s u
    let n := rootRay (solderMetric e) s u
    let A := solderVar e (legDir a)
    rad u • readLow e n a = ((s.val * (v ⬝ᵥ (A *ᵥ v)) / (2 * v 0) : ℝ) : ℂ) := by
  dsimp only
  rw [readLow, Pi.smul_apply, smul_smul, readScale_root hg s hu, probe_var, rootRay_eq,
    mulVec_smul, smul_dotProduct, dotProduct_smul, Complex.real_smul, ← Complex.ofReal_mul]
  simp only [smul_eq_mul]
  refine congrArg _ ?_
  rw [mul_div_assoc', ← mul_assoc, ← mul_assoc]
  rw [mul_inv_cancel_right₀ (hg.base.time_ne s hu), div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rarith

/-! ### Reflection -/

theorem rad_space_eq (n : V 4) :
    rad (space n) = Real.sqrt ((n ⬝ᵥ n + CEFE.mdot n n) / 2) := by
  have hm : ESU.eta *ᵥ n = vecT (-n 0) (space n) := by
    simpa only [vecT_space] using eta_vecT (n 0) (space n)
  rw [rad, dot_split n, mdot_eta, hm, dot_split n, vecT_zero, space_vecT]
  congr 1
  rarith

theorem rad_space_turn [ReflectionAPI] [CovarianceAPI] (q : S3) (n : V 4) :
    rad (space (turnLeg q n)) = rad (space n) := by
  rw [rad_space_eq, rad_space_eq, CovarianceAPI.mdot_turn, turnLeg,
    rot_dot _ (by rw [transpose_transpose]; exact ReflectionAPI.rot4_orth' q)]

theorem readLow_turn [ReflectionAPI] [CovarianceAPI] [Pencil.API]
    (e : Mat 4 4) (n : V 4) (r : Reflection) (q : S3) :
    readLow (turnSolder q e) (turnLeg q n) = connSign r • (viaConnMat r q *ᵥ readLow e n) := by
  rw [readLow, readLow, Pencil.API.probe_turn r, readScale, readScale, CovarianceAPI.metric_turn,
    CovarianceAPI.turnSolder_apply, rad_space_turn, mulVec_smul, smul_comm]

/-! ## Smoothness of the ray Gram matrix -/

theorem switch_support {t h a b : ℝ} {s : Sense}
    (hab : a < b) (hc : coneSwitch a b s t h ≠ 0) :
    0 < h ∧ |s.val * t - h| < b * h := by
  by_cases hh : 0 < h
  · refine ⟨hh, lt_of_not_ge fun he => hc ?_⟩
    rw [coneSwitch, ite_eq_left hh]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr he) (mul_pos (sub_pos.mpr hab) hh).le)
  exact (hc (by rw [coneSwitch, ite_eq_right hh])).elim

theorem switch_support_time {t h : ℝ} {s : Sense} (hc : coneSwitch 0.009 0.01 s t h ≠ 0) :
    |t| ≤ 2 * h := by
  obtain ⟨hh, he⟩ := switch_support (by norm_num) hc
  have htri : |t| ≤ |s.val * t - h| + h := by
    simpa only [sub_add_cancel, abs_mul, Sense.abs_val, one_mul, abs_of_pos hh] using
      abs_add_le (s.val * t - h) h
  have hz : 0.01 * h < 1 * h := mul_lt_mul_of_pos_right (by norm_num) hh
  have : |s.val * t - h| < h := by simpa only [one_mul] using he.trans hz
  rarith [htri, this]

theorem cone_zero {π : V 4} (hp : π ≠ 0) (hu : space π = 0) :
    ∀ᶠ ζ in 𝓝 π, ζ ≠ 0 ∧ coneDiag 0.009 0.01 ζ = 0 := by
  have ht : π 0 ≠ 0 := fun h => hp (vec_ext h hu)
  have he : ∀ᶠ ζ in 𝓝 π, 2 * rad (space ζ) < |-ζ 0| :=
    (continuousAt_const.mul (continuous_rad.comp lin_space.smooth.continuous).continuousAt
      ).eventually_lt (continuous_apply _).continuousAt.neg.abs
      (by simp [hu, ht])
  filter_upwards [eventually_ne_nhds hp, he] with ζ hz he
  have hs (s) : coneSwitch 0.009 0.01 s (-ζ 0) (rad (space ζ)) = 0 :=
    not_ne_iff.mp fun h => he.not_ge (switch_support_time h)
  refine ⟨hz, ?_⟩
  simp only [coneDiag, hs, Complex.ofReal_zero]
  exact diagonal_zero

theorem gram_compact [KitSym] [KitSymOK] : CompactSym 0 rayGram := by
  filter_upwards [KitSymOK.v, KitSymOK.fiber.eventually_nhds] with e hv hf
  intro q π hp
  obtain ⟨hc, hs⟩ := hv q π hp
  constructor
  · by_cases hu : space π = 0
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.fst.eventually hf, continuousAt_snd.snd.eventually
        (cone_zero hp hu)] with w hw he
      have heq := (hw (sph.toSph w.1) _ he.1).v_cone
      rw [he.2, Matrix.mul_zero] at heq
      rw [gram_eq, ← heq, Matrix.zero_mul, smul_zero]
    · have hs' : ContDiffAt ℝ ∞ (fun w : SymArg => space w.2.2) (q.1, e, π) :=
        lin_space.smooth.contDiffAt.comp _ contDiffAt_snd.snd
      have hr := ContDiffAt.comp (f := fun w : SymArg => space w.2.2) (q.1, e, π)
        (contDiffAt_rad hu) hs'
      exact (hr.div_const 2).smul
        (bil_mm.smooth.contDiffAt.comp _ (hc.prodMk (lin_dag.smooth.contDiffAt.comp _ hc)))
  · intro r hr
    rw [Real.rpow_zero, one_smul, gram_eq, gram_eq, hs _ hr, conjTranspose_smul,
      star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc,
      ← Real.rpow_add hr,
      show (-0.5 : ℝ) + -0.5 = -1 by norm_num, Real.rpow_neg_one, space_smul, rad_smul,
      abs_of_pos hr, mul_comm _ r⁻¹, mul_div_assoc', inv_mul_cancel_left₀ hr.ne']

/-! ## Good fibers -/

theorem cov_ne (G : Mat 4 4) (s : Sense) (hu : u ≠ 0) : rootCov G s u ≠ 0 :=
  fun h => hu ((space_rootCov ..).symm.trans (congrArg space h))

section
variable [Primitive] [KitSym]

/-- Collect exact algebra statements at one solder. -/
structure Sane (e : Mat 4 4) : Prop where
  reg : RootReg (solderMetric e)
  sound : Pencil.Sound e
  disp : Dispersion (solderMetric e)
  real : Reality e
  sreal (q) {ζ} (hz : ζ ≠ 0) (hn : quadraticForm e ζ = 0) :
    star (primitiveSym q ζ) = primitiveSym q ζ
  fiber (q) {ζ} (hz : ζ ≠ 0) : SymbolFiber q e ζ
  flux (q s) {u} (hu : u ≠ 0) : Flux q e (rootCov (solderMetric e) s u) s

theorem sane [Pencil.KernelAPI] [DispersionAPI] [KitSymOK] [KitFlux] [PencilCompact] :
    ∀ᶠ e in 𝓝 1, Sane e := by
  have hd : ∀ᶠ e in 𝓝 1, Dispersion (solderMetric e) :=
    smooth_metric.continuous.continuousAt.eventually (metric_unity.symm ▸ DispersionAPI.dispersion)
  filter_upwards [reg, Pencil.KernelAPI.sound, hd, reality, PencilCompact.real_null,
    KitSymOK.fiber, KitFlux.flux] with e hg hs hd hr hr' hf h
  refine ⟨hg, hs, hd, hr, fun q ζ => hr' q ζ, fun q ζ => hf q ζ, ?_⟩
  intro q s u hu
  exact h _ _ (cov_ne _ _ hu) _ (by rw [space_rootCov])

/-! ## Polarization identities -/

omit [Primitive] [KitSym] in
theorem single_sq [SpectralAPI] (s : Sense) (hu : u ≠ 0) :
    (singleTT s u)ᴴ * singleTT s u = singleTT s u := by
  have hp : (senseMat s)ᴴ * senseMat s = senseMat s := by
    rw [senseMat, senseDiag, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i.1 = s <;> simp [hi]
  rw [singleTT, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (senseMat _), hp,
    ttMat_herm, ← Matrix.mul_assoc, senseMat, ttMat_comm, Matrix.mul_assoc, ttMat_mul hu]

namespace Sane
variable (h : Sane e)
include h

theorem gram_root [SpectralAPI] (q : S3) (s : Sense) (hu : u ≠ 0) :
    let π := rootCov (solderMetric e) s u
    (symU q e π)ᴴ * rayGram q e π * symU q e π = (rad u / 2) • singleTT s u := by
  have he := (h.fiber q (cov_ne (solderMetric e) s hu)).root s (by rw [space_rootCov]; rfl)
  dsimp only
  rw [gram_eq, Matrix.mul_smul, Matrix.smul_mul, space_rootCov,
    ← Matrix.mul_assoc, Matrix.mul_assoc, he, ← conjTranspose_conjTranspose (symV q e _),
    ← conjTranspose_mul, he, space_rootCov, single_sq _ hu]

theorem leg_root (q : S3) (s : Sense) (hu : u ≠ 0) (a : Ix.a) :
    let π := rootCov (solderMetric e) s u
    let n := rootRay (solderMetric e) s u
    (symU q e π)ᴴ * legMatrix q e a * symU q e π =
      rad u • readLow e n a • singleTT s u := by
  dsimp only
  rw [legMatrix, (h.flux q s hu).dK, space_rootCov, ← smul_assoc, root_read h.reg _ hu,
    Complex.coe_smul]
  rfl

end Sane

omit [Primitive] [KitSym] in
/-- An opposition contraction factors through compression by the
polarization matrix and its adjoint. -/
theorem compress (U : Matrix Ix.State WaveIx ℂ) (A : Matrix Ix.State Ix.State ℂ)
    (x y : WaveIx → ℂ) :
    (barFiber U *ᵥ x) ⬝ᵥ (A *ᵥ U *ᵥ y) =
      (x ∘ Swap.rev) ⬝ᵥ ((Uᴴ * A * U) *ᵥ y) := by
  have he : barFiber U *ᵥ x = (x ∘ Swap.rev) ᵥ* Uᴴ := by
    funext i
    change barFiber U i ⬝ᵥ x = _
    rw [dotProduct, sum_swap]
    simp only [barFiber, of_apply, Swap.involutive, vecMul, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  rw [he, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

namespace Sane
variable (h : Sane e)
include h

theorem opposition [SpectralAPI] (q : S3) (s : Sense) (hu : u ≠ 0)
    (x : Ix.a → ℂ) (ψ₁ ψ₂ : WaveIx → ℂ) :
    let π := rootCov (solderMetric e) s u
    let n := rootRay (solderMetric e) s u
    let v₁ := symU q e (-π) *ᵥ ψ₁
    let v₂ := symU q e π *ᵥ ψ₂
    legTest q e x v₁ v₂ = (x ⬝ᵥ readLow e n) * (v₁ ⬝ᵥ (rayGram q e π *ᵥ v₂)) * 2 := by
  dsimp only
  rw [dotProduct, legTest, h.real.u q (cov_ne _ _ hu), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [compress, compress, h.leg_root q s hu, h.gram_root q s hu, smul_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem tieFiber [SpectralAPI] [Pencil.API] : TieFiber e where
  reversal _ _ _ _ _ hx hp := reversal h.real h.reg _ hx hp
  scale _ _ _ _ _ _ _ _ hp hr ht := response_scale _ _ _ _ hp hr ht
  gram_rev _ _ hp := gram_rev h.real hp
  gram_herm _ _ _ := gram_herm ..
  gram_root q s _ := h.gram_root q s
  leg_root q s _ := h.leg_root q s
  opposition q s _ := h.opposition q s
  root_read s _ := root_read h.reg s

theorem polar [PencilCompact] [KitPencil] (q : S3) (s : Sense) (hu : u ≠ 0)
    (ψ : WaveIx → ℂ) :
    let ζ := rootCov (solderMetric e) s u
    Pencil.Polar q e ζ (primitiveSym q ζ) (symU q e ζ *ᵥ ψ) := by
  have hz := cov_ne (solderMetric e) s hu
  have hn := h.reg.null s u
  refine ⟨hz, hn, PencilCompact.dot hz, h.sreal q hz hn, ?_⟩
  rw [← KitPencil.k, mulVec_mulVec, (h.flux q s hu).polar, zero_mulVec]

end Sane

end

/-! ## Reduction identity off shell

On the support of a wave polarization the dispersion times a
complementary factor is minus the metric quadratic form. Outside
the cone cutoff no such identity is needed. -/

def rootDiff (e : Mat 4 4) (s : Sense) (ζ : V 4) :=
  ζ 0 - rootCov (solderMetric e) s (space ζ) 0

theorem factor (hg : RootReg (solderMetric e)) (s : Sense) (ζ : V 4) :
    quadraticForm e ζ =
      (solderMetric e)⁻¹ 0 0 * rootDiff e s ζ * rootDiff e (-s) ζ := by
  simpa only [quadraticForm, raised, vecT_space, rootDiff, rootCov, vecT_zero,
    sub_neg_eq_add] using hg.factor (ζ 0) s (space ζ)

theorem dispersion_factor [DispersionAPI] (hg : RootReg (solderMetric e))
    (s : Sense) (ζ : V 4) (hw : coneSwitch 0.009 0.01 s (-ζ 0) (rad (space ζ)) ≠ 0) :
    dPi (solderMetric e) s ζ * complement e ζ s = -quadraticForm e ζ := by
  have hp : dPi (solderMetric e) s ζ = -s.val * rootDiff e s ζ := by
    obtain ⟨hr, h⟩ := switch_support (by norm_num) hw
    rw [dPi_cone _ _ _ (h.le.trans (mul_le_mul_of_nonneg_right (by norm_num) hr.le)),
      rootDiff, rootCov, vecT_zero]
    rarith [val_sq s * hroot (solderMetric e) s (space ζ)]
  rw [hp, factor hg s, complement]
  rw [← rootDiff]
  rarith [val_sq s * ((solderMetric e)⁻¹ 0 0 * rootDiff e s ζ * rootDiff e (-s) ζ)]

section
variable [KitSym] {ζ n : V 4}

theorem Sane.reducer [Primitive] (h : Sane e) [DispersionAPI] (q : S3) (hz : ζ ≠ 0) :
    Reducer q e ζ := by
  have hf := h.fiber q hz
  refine ⟨hf, ?_⟩
  rw [hf.reduction, symPi, Matrix.mul_assoc, C, diagonal_mul_diagonal]
  ext i j : 2
  rw [mul_diagonal, ← Complex.ofReal_mul, Matrix.smul_apply]
  by_cases hw : coneSwitch 0.009 0.01 j.1 (-ζ 0) (rad (space ζ)) = 0
  · rw [← hf.v_cone, coneDiag, mul_diagonal, hw, Complex.ofReal_zero, mul_zero, zero_mul,
      smul_zero]
  rw [← solderMetric, dispersion_factor h.reg _ _ hw, Complex.real_smul, mul_comm]

/-! ## Exact tie cancellation

At a non-null beat covector we apply the pencil tie to the numerator
of our response. For null covectors we will use transversality.
-/

omit [KitSym] in
theorem dot_adj {I K : Type} [Fintype I] [Fintype K] (A : Matrix I K ℂ)
    (x : I → ℂ) (y : K → ℂ) :
    star (Aᴴ *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (A *ᵥ y) := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

namespace Sane

variable [Primitive] [Pencil.API] [KitPencil] [PencilCompact] (h : Sane e)
include h

theorem cancel_off [DispersionAPI] (q : S3) (hz : ζ ≠ 0)
    (hn : quadraticForm e ζ ≠ 0) (hr : n ⬝ᵥ (solderMetric e *ᵥ n) = 0)
    (hb : ζ ⬝ᵥ n = 0) :
    Cancellation q e ζ n := by
  have he := (h.reducer q hz).num_eq (n := n)
  rw [KitPencil.k, J, KitPencil.conn, readLow, mulVec_smul, smul_smul, ← Complex.coe_smul] at he
  have ht := h.sound.tie hn (PencilCompact.dot hz) hr hb he
  apply cancel_num.mpr
  rw [J, KitPencil.conn, dot_adj, readLow, star_smul, Pencil.API.probe_real,
    smul_dotProduct, ht, smul_zero]

end Sane

/-! ## Wave coupling on the sheet

By transversality we can take **both** probe slots to be the
difference of the two ray directions.
-/

def probeWave (q : S3) (e : Mat 4 4) (ζ v w : V 4) :=
  (symU q e ζ)ᴴ *ᵥ (symConn q e ζ)ᴴ *ᵥ probe e v w

theorem coupling_wave (q : S3) (e : Mat 4 4) (ζ n : V 4) :
    coupling q e ζ n = readScale e n • probeWave q e ζ n n := by
  rw [coupling, J, readLow, mulVec_smul, mulVec_smul]; rfl

variable [Pencil.API]

theorem probeWave_bil (q : S3) (e : Mat 4 4) (ζ : V 4) :
    IsBilinearMap ℝ (probeWave q e ζ) where
  add_left := by intros; simp only [probeWave, (Pencil.API.probe_bil e).add_left, mulVec_add]
  add_right := by intros; simp only [probeWave, (Pencil.API.probe_bil e).add_right, mulVec_add]
  smul_left := by intros; simp only [probeWave, (Pencil.API.probe_bil e).smul_left, mulVec_smul]
  smul_right := by intros; simp only [probeWave, (Pencil.API.probe_bil e).smul_right, mulVec_smul]

namespace Sane

variable [Primitive] [KitPencil] [PencilCompact] (h : Sane e)
include h

theorem transverse (q : S3) (s : Sense) (hu : u ≠ 0) (w : V 4) :
    let ζ := rootCov (solderMetric e) s u
    let m := rootRay (solderMetric e) s u
    probeWave q e ζ m w = 0 ∧ probeWave q e ζ w m = 0 := by
  let ζ := rootCov (solderMetric e) s u
  let v := rootVec (solderMetric e) s u
  have ht : probeWave q e ζ v w = 0 ∧ probeWave q e ζ w v = 0 := by
    constructor <;> apply star_eq_zero.mp <;> apply dotProduct_eq_zero_iff.mp <;> intro ψ <;>
      rw [probeWave, KitPencil.conn, dot_adj, dot_adj, Pencil.API.probe_real]
    · exact (h.sound.transverse (h.polar q s hu ψ) w).1
    · exact (h.sound.transverse (h.polar q s hu ψ) w).2
  change probeWave q e ζ ((v 0)⁻¹ • v) w = 0 ∧ probeWave q e ζ w ((v 0)⁻¹ • v) = 0
  have hb := probeWave_bil q e ζ
  rw [hb.smul_left, hb.smul_right, ht.1, ht.2, smul_zero]
  exact ⟨rfl, rfl⟩

theorem coupling_root (q : S3) (s : Sense) (hu : u ≠ 0) (n : V 4) :
    let ζ := rootCov (solderMetric e) s u
    let m := rootRay (solderMetric e) s u
    coupling q e ζ n = readScale e n • probeWave q e ζ (n - m) (n - m) := by
  intro ζ m
  rw [coupling_wave]
  have hb := probeWave_bil q e ζ
  let v := n - m
  have ht (w) : probeWave q e ζ m w = 0 ∧ probeWave q e ζ w m = 0 :=
    h.transverse q s hu w
  have he : probeWave q e ζ (v + m) (v + m) = probeWave q e ζ v v := by
    rw [hb.add_left, (ht _).1, add_zero, hb.add_right, (ht _).2, add_zero]
  rw [show v + m = n from sub_add_cancel n m] at he
  rw [he]

theorem coupling_root_zero (q : S3) (s : Sense) (hu : u ≠ 0) :
    coupling q e (rootCov (solderMetric e) s u) (rootRay (solderMetric e) s u) = 0 := by
  rw [coupling_wave, (h.transverse q s hu _).1, smul_zero]

end Sane

end

/-! ## Quadratic collinear vanishing

We estimate the polarized cubic on three (not necessarily summing)
null covectors. Use homogeneity to put their spatial frequencies
on a sphere. The quadratic gain is in the size of the differences
of their *signed* spatial directions; this follows by smoothness
and first-order collinear vanishings in pencil algebra.
-/

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {e : E → Mat 4 4} {v : E → V 3}

namespace SoftAt

theorem cov {s : Sense} (he : SoftAt e x) (hv : SoftAt v x)
    (he1 : e x = 1) (hne : v x ≠ 0) :
    SoftAt (fun y => rootCov (solderMetric (e y)) s (v y)) x := by
  filter_upwards [he.post smooth_metric, hv, hv.cont.eventually_ne hne,
    he.cont.eventually (he1.symm ▸ reg)] with y hg hv hn hr
  exact hr.base.cd_rootCov (A := fun y => solderMetric (e y)) _ hg hv hn

theorem ray {s : Sense} (he : SoftAt e x) (hv : SoftAt v x)
    (he1 : e x = 1) (hne : v x ≠ 0) :
    SoftAt (fun y => rootRay (solderMetric (e y)) s (v y)) x := by
  filter_upwards [he.post smooth_metric, hv, hv.cont.eventually_ne hne,
    he.cont.eventually (he1.symm ▸ reg)] with y hg hv hn hr
  exact hr.base.cd_rootRay (A := fun y => solderMetric (e y)) _ hg hv hn

variable {q : E → V 4} {q₀ : S3} {ζ : E → V 4}

theorem symbol {I L : Type} [Fintype I] [Fintype L] {sym : ASym I L} {m : ℝ}
    (hs : CompactSym m sym) (hq : SoftAt q x) (he : SoftAt e x) (hz : SoftAt ζ x)
    (hq0 : q x = q₀.1) (he1 : e x = 1) (hne : ζ x ≠ 0) :
    SoftAt (fun y => sym (sph.toSph (q y)) (e y) (ζ y)) x := by
  have h : SoftAt (ambient sym) (q x, e x, ζ x) := by
    rw [hq0, he1]; exact ambient_soft hs q₀ hne
  exact (hq.pair (he.pair hz)).comp h

variable [Primitive] [KitSym] [KitSymOK] [Pencil.API] [KitPencil]

theorem leg (a : Ix.a) (hq : SoftAt q x) (he : SoftAt e x)
    (hq0 : q x = q₀.1) (he1 : e x = 1) :
    SoftAt (fun y => legMatrix (sph.toSph (q y)) (e y) a) x := by
  let f (y : E) (e : Mat 4 4) := symK (sph.toSph (q y)) e clock
  have hf : SoftAt (Function.uncurry f) (x, e x) :=
    symbol KitSymOK.k (pre contDiff_fst hq) (.of_global contDiff_snd) (.of_global contDiff_const)
      hq0 he1 (fun h => one_ne_zero (congrFun h 0))
  have h : (fun y => legMatrix (sph.toSph (q y)) (e y) a) =
      (fun y => fderiv ℝ (f y) (e y) (legDir a)) := by
    funext y
    simp only [f, KitPencil.k]
    exact ((Pencil.API.K_hasFDeriv ..).2 _).symm
  rw [h]
  filter_upwards [he, (continuousAt_id.prodMk_nhds he.cont).eventually hf] with y he hf
  exact (hf.fderiv he (by simp)).clm_apply contDiffAt_const

theorem test {x₁ : E → Ix.a → ℂ} {x₂ x₃ : E → Column}
    (hq : SoftAt q x) (he : SoftAt e x) (h₁ : SoftAt x₁ x) (h₂ : SoftAt x₂ x)
    (h₃ : SoftAt x₃ x) (hq0 : q x = q₀.1) (he1 : e x = 1) :
    SoftAt (fun y => legTest (sph.toSph (q y)) (e y) (x₁ y) (x₂ y) (x₃ y)) x := by
  let f (a) (y) := x₂ y ⬝ᵥ (legMatrix (sph.toSph (q y)) (e y) a *ᵥ x₃ y)
  have hb (a) : SoftAt (f a) x :=
    h₂.bil ((leg a hq he hq0 he1).bil h₃ bil_mv) bil_dot
  filter_upwards [h₁, eventually_all.mpr hb] with y h₁ hb
  exact ContDiffAt.sum fun a _ => (contDiffAt_pi.mp h₁ a).mul (hb a)

end SoftAt
end Smooth

namespace Collinear

abbrev Amp := WaveIx → ℂ

def tri [KitSym] (q : S3) (e : Mat 4 4) (z₁ z₂ z₃ : V 4) (ψ₁ ψ₂ ψ₃ : Amp) :=
  legTest q e (symConn q e z₁ *ᵥ (symU q e z₁ *ᵥ ψ₁))
    (symU q e z₂ *ᵥ ψ₂) (symU q e z₃ *ᵥ ψ₃)

/-- Parameterize a null covector using the signed spatial direction. -/
def z (s : Sense) (e : Mat 4 4) (d : V 3) :=
  rootCov (solderMetric e) s (s.val • d)

theorem sp_ne (s : Sense) {d : V 3} (hd : d ≠ 0) : s.val • d ≠ 0 :=
  smul_ne_zero (val_ne s) hd

theorem z_ne (s : Sense) (e : Mat 4 4) {d : V 3} (hd : d ≠ 0) : z s e d ≠ 0 :=
  cov_ne _ _ (sp_ne s hd)

theorem parallel (s r : Sense) (e : Mat 4 4) (d : V 3) :
    ∃ a : ℝ, z r e d = a • z s e d := by
  have h : r = s ∨ r = -s := by cases r <;> cases s <;> decide
  rcases h with rfl | rfl
  · exact ⟨1, (one_smul ..).symm⟩
  exact ⟨-1, by rw [z, Sense.val_neg, neg_smul, rootCov_neg, neg_one_smul]; rfl⟩

theorem signed_eq (s : Sense) (u : V 3) :
    s.val • signedDir s u = dir u := by
  rw [signedDir, smul_smul, mul_div_assoc', ← sq, val_sq, one_div]
  rfl

theorem signed_unit (s : Sense) (hu : u ≠ 0) : rad (signedDir s u) = 1 := by
  have h := congrArg rad (signed_eq s u)
  rwa [rad_smul, Sense.abs_val, one_mul, rad_dir hu] at h

theorem z_signed (s : Sense) (e : Mat 4 4) (u : V 3) :
    rootCov (solderMetric e) s u = rad u • z s e (signedDir s u) := by
  rw [z, signed_eq, ← rootCov_smul _ _ (rad_nonneg _), rad_smul_dir]

abbrev Frame := (V 4 × Mat 4 4) × (V 3 × Amp) × (V 3 × Amp) × (V 3 × Amp)
abbrev Chart := Frame × ℝ
def d1 (x : Chart) := x.1.2.1.1
def d2 (x : Chart) := d1 x + x.2 • x.1.2.2.1.1
def d3 (x : Chart) := d1 x + x.2 • x.1.2.2.2.1

variable (s r m : Sense)

/-- Scaling away from collinear triples. -/
def cubic [KitSym] (x : Chart) :=
  let e := x.1.1.2
  tri (sph.toSph x.1.1.1) e (z s e (d1 x)) (z r e (d2 x)) (z m e (d3 x))
    x.1.2.1.2 x.1.2.2.1.2 x.1.2.2.2.2

theorem smooth_d1 : ContDiff ℝ ∞ d1 := contDiff_fst.snd.fst.fst

theorem smooth_d2 : ContDiff ℝ ∞ d2 :=
  smooth_d1.add (contDiff_snd.smul contDiff_fst.snd.snd.fst.fst)

theorem smooth_d3 : ContDiff ℝ ∞ d3 :=
  smooth_d1.add (contDiff_snd.smul contDiff_fst.snd.snd.snd.fst)

theorem soft_z {x : Chart} {d : Chart → V 3} (he : x.1.1.2 = 1)
    (hd : ContDiff ℝ ∞ d) (hne : d x ≠ 0) :
    SoftAt (fun y => z s y.1.1.2 (d y)) x :=
  .cov (.of_global contDiff_fst.fst.snd) (.of_global ((contDiff_const (c := s.val)).smul hd))
    he (sp_ne s hne)

variable [KitSym]

theorem soft [Primitive] [Pencil.API] [KitPencil] [KitSymOK]
    {x : Chart} {q : S3} (hq : x.1.1.1 = q.1) (he : x.1.1.2 = 1)
    (h₁ : d1 x ≠ 0) (h₂ : d2 x ≠ 0) (h₃ : d3 x ≠ 0) :
    SoftAt (cubic s r m) x := by
  have hq' : SoftAt (fun y => y.1.1.1) x := .of_global contDiff_fst.fst.fst
  have he' : SoftAt (fun y => y.1.1.2) x := .of_global contDiff_fst.fst.snd
  have z₁ := soft_z s he smooth_d1 h₁
  have z₂ := soft_z r he smooth_d2 h₂
  have z₃ := soft_z m he smooth_d3 h₃
  have u₁ := SoftAt.symbol KitSymOK.u hq' he' z₁ hq he (z_ne _ _ h₁)
  have u₂ := SoftAt.symbol KitSymOK.u hq' he' z₂ hq he (z_ne _ _ h₂)
  have u₃ := SoftAt.symbol KitSymOK.u hq' he' z₃ hq he (z_ne _ _ h₃)
  have c₁ := SoftAt.symbol KitSymOK.conn hq' he' z₁ hq he (z_ne _ _ h₁)
  exact .test hq' he'
    (c₁.bil (u₁.bil (.of_global contDiff_fst.snd.fst.snd) bil_mv) bil_mv)
    (u₂.bil (.of_global contDiff_fst.snd.snd.fst.snd) bil_mv)
    (u₃.bil (.of_global contDiff_fst.snd.snd.snd.snd) bil_mv)
    hq he

section Path

variable [Primitive] [KitPencil]

theorem tri_spin (q : S3) (e : Mat 4 4) (z₁ z₂ z₃ : V 4) (ψ₁ ψ₂ ψ₃ : Amp) :
    tri q e z₁ z₂ z₃ ψ₁ ψ₂ ψ₃ =
      Pencil.spin q e (primitiveSym q z₁)
        (symU q e z₁ *ᵥ ψ₁) (symU q e z₂ *ᵥ ψ₂) (symU q e z₃ *ᵥ ψ₃) := by
  rw [tri, KitPencil.conn]; rfl

def UDiff (e : Mat 4 4) : Prop :=
  ∀ q ζ, ζ ≠ 0 → ContDiffAt ℝ ∞ (symU q e) ζ

omit [Primitive] [KitPencil] in
theorem udiff [KitSymOK] : ∀ᶠ e in 𝓝 1, UDiff e := by
  filter_upwards [KitSymOK.u] with e h
  intro q ζ hne
  have hid : ContDiffAt ℝ ∞ (fun t => (q.1, e, t)) ζ :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have : ContDiffAt ℝ ∞ (symU (sph.toSph q.1) e) ζ :=
    (h q ζ hne).1.comp (f := fun t => (q.1, e, t)) ζ hid
  rwa [sph_id] at this

variable [PencilCompact] [PrimitiveSymbol]

theorem path (h : Sane e) (hu : UDiff e) (q : S3) (ψ : Amp) {d : ℝ → V 3}
    (hd : ContDiff ℝ ∞ d) (hne : d 0 ≠ 0) :
    let ζ := fun t => z s e (d t)
    Pencil.PolarPath q e ζ (fun t => primitiveSym q (ζ t)) (fun t => symU q e (ζ t) *ᵥ ψ) := by
  intro ζ
  have hz : ζ 0 ≠ 0 := z_ne _ _ hne
  have cdz : ContDiffAt ℝ ∞ ζ 0 :=
    h.reg.base.cd_rootCov (A := fun _ => solderMetric e) _ contDiffAt_const
      ((contDiffAt_const (c := s.val)).smul hd.contDiffAt) (sp_ne s hne)
  have cdv : ContDiffAt ℝ ∞ (fun t => symU q e (ζ t) *ᵥ ψ) 0 :=
    bil_mv.smooth.contDiffAt.comp _ (((hu q _ hz).comp _ cdz).prodMk contDiffAt_const)
  have cdp : ContDiffAt ℝ ∞ (fun t => primitiveSym (sph.toSph q.1) (ζ t)) 0 :=
    (PrimitiveSymbol.smooth (q := q) hz).comp (f := fun t => (q.1, ζ t)) _
      (contDiffAt_const.prodMk cdz)
  rw [sph_id] at cdp
  refine ⟨?_, cdz.differentiableAt (by decide), cdp.differentiableAt (by decide),
    cdv.differentiableAt (by decide)⟩
  filter_upwards [hd.continuous.continuousAt.eventually_ne hne] with t ht using
    h.polar q s (sp_ne s ht) ψ

omit [KitSym] [Primitive] [KitPencil] [PencilCompact] [PrimitiveSymbol] in
private theorem polarAt {q : S3} {ζ : ℝ → V 4} {u : ℝ → Fin 4 → ℂ} {v : ℝ → Column}
    (p : Pencil.PolarPath q e ζ u v) {z : V 4} (h : ζ 0 = z) :
    Pencil.Polar q e z (u 0) (v 0) := by
  rw [← h]; exact p.polar.self_of_nhds

theorem tangent {w : Frame} (h : Sane w.1.2) (hu : UDiff w.1.2)
    (h₁ : d1 (w, 0) ≠ 0) :
    cubic s r m (w, 0) = 0 ∧ HasDerivAt (fun t => cubic s r m (w, t)) 0 0 := by
  let q := sph.toSph w.1.1
  let e := w.1.2
  have hid : ContDiff ℝ ∞ (fun t : ℝ => (w, t)) := contDiff_const.prodMk contDiff_id
  have e₂ : d2 (w, 0) = d1 (w, 0) := by simp [d2]
  have e₃ : d3 (w, 0) = d1 (w, 0) := by simp [d3]
  have p₁ := path s h hu q w.2.1.2 (smooth_d1.comp hid) h₁
  have p₂ := path r h hu q w.2.2.1.2 (smooth_d2.comp hid) (e₂.trans_ne h₁)
  have p₃ := path m h hu q w.2.2.2.2 (smooth_d3.comp hid) (e₃.trans_ne h₁)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, z r e (d2 (w, 0)) = a • z s e (d1 (w, 0)) := by
    rw [e₂]; exact parallel ..
  obtain ⟨b, hb⟩ : ∃ b : ℝ, z m e (d3 (w, 0)) = b • z s e (d1 (w, 0)) := by
    rw [e₃]; exact parallel ..
  simp only [cubic, tri_spin]
  refine ⟨?_, h.sound.collinear_deriv p₁ p₂ p₃ ha hb⟩
  exact h.sound.collinear (polarAt p₁ rfl) (polarAt p₂ ha) (polarAt p₃ hb)

variable [Pencil.API] [KitSymOK] [Pencil.KernelAPI] [DispersionAPI] [KitFlux]

theorem second {x : Chart} {q : S3} (hq : x.1.1.1 = q.1) (he : x.1.1.2 = 1)
    (h₁ : d1 x ≠ 0) (h₂ : d2 x ≠ 0) (h₃ : d3 x ≠ 0) :
    Split.Second (cubic s r m) x := by
  refine Split.second_of_tangent (soft s r m hq he h₁ h₂ h₃) ?_
  have hef : Tendsto (fun y => y.1.1.2) (𝓝 x) (𝓝 1) :=
    he ▸ continuousAt_fst.fst.snd
  filter_upwards [hef.eventually sane, hef.eventually udiff,
    smooth_d1.continuous.continuousAt.eventually_ne h₁] with ⟨w, t⟩ h hu hn
  rintro (ht : t = 0)
  subst t
  exact tangent s r m h hu hn

end Path

end Collinear

/-! ### Compactness and scaling -/

theorem sense_std (s : Hy Sense) : ∃ r : Sense, Ev (s = r) := by
  have h : Ev (s = .pos ∨ s = .neg) := .of_forall (by intro; cases s <;> decide)
  rcases ev_or.mp h with hp | hn
  · exact ⟨_, hp⟩
  · exact ⟨_, hn⟩

theorem s3_limit (q : Hy S3) : ∃ q₀ : S3, To (q.1) q₀.1 := by
  obtain ⟨q₀, -, h⟩ := To.of_compact (x := q) isCompact_univ (.of_forall trivial)
  exact ⟨_, h.post continuous_subtype_val.continuousAt⟩

theorem unit_limit {n : ℕ} {d : Hy (V n)} (h : Ev (rad d = 1)) :
    ∃ d₀ : V n, d₀ ≠ 0 ∧ To d d₀ := by
  obtain ⟨d₀, hd, ht⟩ := To.of_compact (isCompact_rad_eq _) h
  change rad d₀ = 1 at hd
  exact ⟨_, rad_pos_iff.mp (hd.symm ▸ one_pos), ht⟩

/-- Factor a vector by a scale dominating it (zeros allowed). -/
theorem split_vector {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Hy E} {g : Hy ℝ} (h : ‖v‖ ≲ g) :
    ∃ w : Hy E, ‖w‖ ≲ 1 ∧ Ev (v = g • w) := by
  refine ⟨g⁻¹ • v, by vgrow [h], ?_⟩
  have he : Ev (g = 0 → ‖v‖ = 0) := ev_imp.mpr (by intro h0; vgrow [h, h0])
  filter_upwards [he] with i he
  by_cases hz : g = 0
  · rw [hz, zero_smul, norm_eq_zero.mp (he hz)]
  exact (smul_inv_smul₀ hz v).symm

namespace Collinear

variable [KitSym]

section Unit

variable [Primitive] [PrimitiveSymbol] [Pencil.API] [KitPencil] [PencilCompact]
  [KitSymOK] [Pencil.KernelAPI] [DispersionAPI] [KitFlux]

theorem cubic_bound {x : Hy Chart} {x₀ : Chart} (s r m : Hy Sense) (hx : To x x₀)
    {q : S3} (hq : x₀.1.1.1 = q.1) (he : x₀.1.1.2 = 1)
    (h₁ : d1 x₀ ≠ 0) (h₂ : d2 x₀ ≠ 0) (h₃ : d3 x₀ ≠ 0) :
    ‖cubic s r m x‖ ≲ x.2 ^ 2 := by
  obtain ⟨s₀, hs⟩ := sense_std s
  obtain ⟨r₀, hr⟩ := sense_std r
  obtain ⟨m₀, hm⟩ := sense_std m
  refine ((second s₀ r₀ m₀ hq he h₁ h₂ h₃).bound hx).congr ?_ (.of_forall rfl)
  filter_upwards [hs, hr, hm] with i hs hr hm
  rw [hs, hr, hm]

theorem unit (q : Hy S3) {e : Hy (Mat 4 4)} (he : To e 1) (s r m : Hy Sense)
    {d f g : Hy (V 3)} (hd : Ev (rad d = 1)) (hf : Ev (rad f = 1)) (hg : Ev (rad g = 1))
    {ψ₁ ψ₂ ψ₃ : Hy Amp} (h₁ : ‖ψ₁‖ ≲ 1) (h₂ : ‖ψ₂‖ ≲ 1) (h₃ : ‖ψ₃‖ ≲ 1) :
    ‖tri q e (z s e d) (z r e f) (z m e g) ψ₁ ψ₂ ψ₃‖ ≲ (‖d - f‖ + ‖d - g‖) ^ 2 := by
  obtain ⟨q₀, hq⟩ := s3_limit q
  obtain ⟨d₀, nd, hd⟩ := unit_limit hd
  obtain ⟨f₀, nf, hf⟩ := unit_limit hf
  obtain ⟨g₀, ng, hg⟩ := unit_limit hg
  let t : Hy ℝ := ‖d - f‖ + ‖d - g‖
  let t₀ := ‖d₀ - f₀‖ + ‖d₀ - g₀‖
  have ht : To t t₀ := (hd.sub hf).norm.add (hd.sub hg).norm
  obtain ⟨a, ha, ea⟩ := split_vector (show ‖f - d‖ ≲ t by
    unfold t; ugrow [show Ev (‖f - d‖ = ‖d - f‖) from .of_forall (norm_sub_rev ..)])
  obtain ⟨b, hb, eb⟩ := split_vector (show ‖g - d‖ ≲ t by
    unfold t; ugrow [show Ev (‖g - d‖ = ‖d - g‖) from .of_forall (norm_sub_rev ..)])
  obtain ⟨a₀, ha⟩ := To.of_bound ha
  obtain ⟨b₀, hb⟩ := To.of_bound hb
  obtain ⟨α, hα⟩ := To.of_bound h₁
  obtain ⟨β, hβ⟩ := To.of_bound h₂
  obtain ⟨γ, hγ⟩ := To.of_bound h₃
  let x : Hy Chart := (((q.1, e), (d, ψ₁), (a, ψ₂), (b, ψ₃)), t)
  let x₀ : Chart := (((q₀.1, 1), (d₀, α), (a₀, β), (b₀, γ)), t₀)
  have hx : To x x₀ :=
    ((hq.pair he).pair ((hd.pair hα).pair ((ha.pair hβ).pair (hb.pair hγ)))).pair ht
  have e₂ : Ev (d2 x = f) := ea.mono fun h => (sub_eq_iff_eq_add'.mp h).symm
  have e₃ : Ev (d3 x = g) := eb.mono fun h => (sub_eq_iff_eq_add'.mp h).symm
  have n₂ : d2 x₀ ≠ 0 :=
    (tendsto_nhds_unique (hx.post smooth_d2.continuous.continuousAt) (hf.of_ev e₂)).trans_ne nf
  have n₃ : d3 x₀ ≠ 0 :=
    (tendsto_nhds_unique (hx.post smooth_d3.continuous.continuousAt) (hg.of_ev e₃)).trans_ne ng
  refine (cubic_bound s r m hx (q := q₀) rfl rfl nd n₂ n₃).congr ?_ (.of_forall rfl)
  filter_upwards [e₂, e₃] with i h₂ h₃
  rw [cubic, h₂, h₃]
  dsimp only [x, d1]
  rw [sph_id]

end Unit

end Collinear

structure Scaling [KitSym] (e : Mat 4 4) : Prop where
  k (q) {ζ} {t : ℝ} (hne : ζ ≠ 0) (ht : 0 < t) :
    symK q e (t • ζ) = symK q e ζ
  u (q) {ζ t} (hne : ζ ≠ 0) (ht : 0 < t) :
    symU q e (t • ζ) = Real.sqrt t • symU q e ζ
  conn (q) {ζ} {t : ℝ} (hne : ζ ≠ 0) (ht : 0 < t) :
    symConn q e (t • ζ) = t⁻¹ • symConn q e ζ

theorem scaling [KitSym] [KitSymOK] : ∀ᶠ e in 𝓝 1, Scaling e := by
  filter_upwards [KitSymOK.k, KitSymOK.u, KitSymOK.conn] with e hk hu hc
  constructor <;> intro q ζ t h ht
  · rw [(hk q _ h).2 t ht, Real.rpow_zero, one_smul]
  · rw [(hu q _ h).2 t ht, Real.sqrt_eq_rpow, show (0.5 : ℝ) = 1 / 2 by norm_num]
  · rw [(hc q _ h).2 t ht, Real.rpow_neg_one]

theorem test_scale (q : S3) (e : Mat 4 4) (x : Ix.a → ℂ) (y z : Column) (a b c : ℝ) :
    legTest q e (a • x) (b • y) (c • z) = (a * (b * c)) • legTest q e x y z := by
  rw [legTest, legTest, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
      smul_mul_assoc, mul_smul_comm, smul_smul]

namespace Collinear

private theorem scales {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (r s t : ℝ) :
    a⁻¹ * (Real.sqrt a * r) * (Real.sqrt b * s * (Real.sqrt c * t)) =
      Real.sqrt (b * c / a) * r * s * t := by
  rw [Real.sqrt_div (mul_nonneg hb hc), Real.sqrt_mul hb, div_eq_mul_inv]
  have he : (Real.sqrt a)⁻¹ = a⁻¹ * Real.sqrt a :=
    inv_eq_of_mul_eq_one_right (by rw [mul_left_comm, Real.mul_self_sqrt ha.le,
      inv_mul_cancel₀ ha.ne'])
  rw [he]
  rarith

variable [KitSym]

theorem tri_scale (q : S3) (h : Scaling e) (ψ₁ ψ₂ ψ₃ : Amp)
    {z₁ z₂ z₃ : V 4} (n₁ : z₁ ≠ 0) (n₂ : z₂ ≠ 0) (n₃ : z₃ ≠ 0)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (r s t : ℝ) :
    tri q e (a • z₁) (b • z₂) (c • z₃) (r • ψ₁) (s • ψ₂) (t • ψ₃) =
      (Real.sqrt (b * c / a) * r * s * t) • tri q e z₁ z₂ z₃ ψ₁ ψ₂ ψ₃ := by
  rw [tri, h.conn q n₁ ha, h.u q n₁ ha, h.u q n₂ hb, h.u q n₃ hc]
  simp only [smul_mulVec]
  simp only [mulVec_smul, smul_smul, test_scale, scales ha hb.le hc.le]
  rfl

variable [Primitive] [PrimitiveSymbol] [Pencil.API] [KitPencil] [PencilCompact]
  [KitSymOK] [Pencil.KernelAPI] [DispersionAPI] [KitFlux]

theorem full (q : Hy S3) {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1)
    (s r m : Hy Sense) {u v w : Hy (V 3)}
    (hu : Ev (u ≠ 0)) (hv : Ev (v ≠ 0)) (hw : Ev (w ≠ 0)) (ψ₁ ψ₂ ψ₃ : Hy Amp) :
    ‖tri q e (rootCov (solderMetric e) s u) (rootCov (solderMetric e) r v)
      (rootCov (solderMetric e) m w) ψ₁ ψ₂ ψ₃‖ ≲
      (‖signedDir s u - signedDir r v‖ + ‖signedDir s u - signedDir m w‖) ^ 2 *
      Real.sqrt (rad v * rad w / rad u) * ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ := by
  have he := To.of_small he
  obtain ⟨x, hx, ex⟩ := split_vector (show ‖ψ₁‖ ≲ ‖ψ₁‖ by ugrow [])
  obtain ⟨y, hy, ey⟩ := split_vector (show ‖ψ₂‖ ≲ ‖ψ₂‖ by ugrow [])
  obtain ⟨z', hz, ez⟩ := split_vector (show ‖ψ₃‖ ≲ ‖ψ₃‖ by ugrow [])
  have unit₁ : Ev (rad (signedDir s u) = 1) := hu.mono (signed_unit s)
  have unit₂ : Ev (rad (signedDir r v) = 1) := hv.mono (signed_unit r)
  have unit₃ : Ev (rad (signedDir m w) = 1) := hw.mono (signed_unit m)
  have heq : Ev (tri q e (rootCov (solderMetric e) s u) (rootCov (solderMetric e) r v)
      (rootCov (solderMetric e) m w) ψ₁ ψ₂ ψ₃ =
    (Real.sqrt (rad v * rad w / rad u) * ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖) •
      tri q e (z s e (signedDir s u)) (z r e (signedDir r v)) (z m e (signedDir m w)) x y z') := by
    filter_upwards [hu, hv, hw, ex, ey, ez, he.ev scaling, unit₁, unit₂, unit₃]
      with i hu hv hw ex ey ez h h₁ h₂ h₃
    have n {d : V 3} (hd : rad d = 1) : d ≠ 0 :=
      rad_pos_iff.mp (by rw [hd]; exact one_pos)
    rw [z_signed, z_signed, z_signed, ← tri_scale q h x y z' (z_ne s e (n h₁))
      (z_ne r e (n h₂)) (z_ne m e (n h₃)) (rad_pos_iff.mpr hu) (rad_pos_iff.mpr hv)
      (rad_pos_iff.mpr hw), ← ex, ← ey, ← ez]
  vgrow [heq, unit q he s r m unit₁ unit₂ unit₃ hx hy hz]

end Collinear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra
