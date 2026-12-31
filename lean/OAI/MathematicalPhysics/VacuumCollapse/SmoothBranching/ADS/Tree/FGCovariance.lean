module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.FGLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory

/-!
# Through the horizon

Core geometric steps for relating the Ward quartic expression to
the flat tree integral (ADS qquartic).

* Propagate the finite variations of the Einstein operator through
  the two-sheet flat chart by covariance and continuity. This gives
  the volume integral formula as well.
* Compactify arbitrary rapid fields from the plane through the horizon,
  using removable vanishing jets.
* Build the probe method for converting the wall charge to Fourier
  space. This uses only Green and solutions with simple wall Fourier
  supports and known corners. The target lemma for probes on a given
  frequency region is `ReadsOn`. We reduce off-cone probing to the
  projected case, building gauge probes from scratch. We do not need
  a general uniqueness result for wall-to-corner.
* Control the corner of an arbitrary gentle field as a weighted
  L² function in flat wall coordinates, for passing across the cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Function _root_.Filter _root_.Set MeasureTheory Matrix
open Plane Ward RSec
open scoped Matrix.Norms.Elementwise _root_.ContDiff Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastComplex CartVolume

sb_fix_matrix

namespace Lens

open WAction Cal Ext

/-! ## Covariance of all volume terms -/

variable {x : V 4}

theorem metric_plane (X : V 4) : EE.Spot.IsMetricAt Plane.bg X := by
  have hd : Plane.eta.det * Plane.eta.det = 1 := by rw [← det_mul, eta_mul_self, det_one]
  exact ⟨fun i j => nice_const _, .of_forall (fun _ => eta_transpose),
    left_ne_zero_of_mul_eq_one hd⟩

theorem nice_r (X : V 4) : nice r X := nice_proj _

theorem vol_eq (x : V 4) : volB x = (sph.factor (sp x) : ℂ) ^ 3 := rfl

theorem nice_volB : nice volB x :=
  (nice_map (E := ℂ) (nice_real.mpr
    (.of_contDiff ((sph.contDiff_factor ∞).comp contDiff_sp)))).pow 3

/-- Density ratio. -/
def ratio (x : V 4) : ℂ := volB x / scale x ^ 4

/-- Change of frame for a densitized compact equation. -/
def over (x : V 4) (a : CM 4) : CM 4 :=
  scale x ^ 2 • ratio x •
    ((WAction.jac ℂ coord x)⁻¹ * a * ((WAction.jac ℂ coord x)⁻¹)ᵀ)

theorem over_zero : over x 0 = 0 := by simp [over]

theorem over_add (a b : CM 4) : over x (a + b) = over x a + over x b := by
  simp only [over, mul_add, add_mul, smul_add]

section

variable [Dia.API]

theorem nice_coord (hx : Dia.dscale x ≠ 0) : niceV coord x :=
  niceV_real.mpr ((eventually_regular hx).mono fun _ hy => smooth_coord hy)

theorem nice_scale (hx : Dia.dscale x ≠ 0) : nice scale x :=
  (eventually_regular hx).mono fun _ hy => smooth_scale hy

theorem Jac_eq (hx : Dia.dscale x ≠ 0) : Jac coord x = jacmat coord x :=
  Matrix.ext fun i j => ((nice_coord hx).fderiv_D j i).symm

theorem jac_eq (hx : Dia.dscale x ≠ 0) : WAction.jac ℂ coord x = cm (jacmat coord x) := by
  rw [WAction.jac, Jac_eq hx]; rfl

theorem pull_eq (hx : Dia.dscale x ≠ 0) (h : Field4) :
    WAction.pull coord scale h x = tilt (frame x) (h (coord x)) := by
  rw [WAction.pull, jac_eq hx, frame_eq hx, smul_tilt]; rfl

theorem covariance [WAction.Theory] (hx : Dia.dscale x ≠ 0) (hz : 0 < defZ x) :
    Covariant coord scale r Collar.z Plane.bg x 1 volB (ratio x) := by
  refine Theory.covariant (Fintype.card_fin _) (nice_coord hx)
    (Jac_eq hx ▸ jac_ne hx) (nice_scale hx) (scale_pos hx).ne' (nice_r _)
    (show 0 < r (coord x) from mem_upper hx hz).ne'
    ((eventually_regular hx).mono fun _ hy => (z_coord hy).symm)
    (metric_plane _) _ _ _ ?_
  rw [Pi.one_apply, mul_one, ratio, Complex.real_smul, Complex.ofReal_pow]
  exact (mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (scale_pos hx).ne'))).symm

theorem data_eq [Collar.Theory] (hx : Dia.dscale x ≠ 0) :
    data Collar.z volB baseB x = data Collar.z volB (WAction.pull coord scale Plane.bg) x :=
  data_congr' _ FG.nice_base ((eventually_regular hx).mono fun _ hy =>
    ((pull_eq hy Plane.bg).trans (tilt_frame hy)).symm) rfl

end

end Lens

section

open Cal WAction Ext Lens
namespace Linked

variable {o p : Bool} {h k l : Field4} {H K J : TDisk} {x : V 4}

theorem symAt (hh : Linked o h H) (X : V 4) : SymAt h X :=
  ⟨hh.nice X, .of_forall hh.symm⟩

section

variable [Dia.API]

theorem slot (hh : Linked o h H) (hx : Dia.dscale x ≠ 0)
    {f : TDisk → CM 4} (hf : Slot x f) :
    f H = sign o x • f (WAction.pull coord scale h) := by
  rw [← hf.smul _ (nice_pull (nice_coord hx) (nice_scale hx) (hh.nice _))]
  exact hf.congr (hh.nice_disk _) (((eventually_regular hx).and (eventually_sign o hx)).mono
    fun y ⟨hy, hs⟩ => by rw [hh.chart _ hy, hs, Pi.smul_apply, pull_eq hy])

variable [Collar.Theory] [WAction.Theory]

theorem lift₁ (hh : Linked o h H) (hx : Dia.dscale x ≠ 0) (hz : 0 < defZ x) :
    L H x = sign o x • over x (dS r 1 Plane.bg h (coord x)) := by
  rw [L, dS, hh.slot hx (dT_slot ..), dT, data_eq hx, ← dT,
    (covariance hx hz).dT_pull _ (hh.symAt _)]
  rfl

theorem lift₂ (hh : Linked o h H) (hk : Linked p k K) (hx : Dia.dscale x ≠ 0)
    (hz : 0 < defZ x) :
    M H K x = (sign o x * sign p x) • over x (d2S r 1 Plane.bg h k (coord x)) := by
  rw [M, d2S, hh.slot hx (d2T_slot1 ..), hk.slot hx (d2T_slot2 ..),
    d2T, data_eq hx, ← d2T, smul_smul, (covariance hx hz).d2T_pull _ (hh.symAt _) (hk.symAt _)]
  rfl

theorem lift₃ (hh : Linked o h H) (hk : Linked o k K) (hl : Linked o l J)
    (hx : Dia.dscale x ≠ 0) (hz : 0 < defZ x) :
    Ward.N H K J x = sign o x • over x (d3S r 1 Plane.bg h k l (coord x)) := by
  rw [Ward.N, d3S, hh.slot hx (d3T_slot1 ..), hk.slot hx (d3T_slot2 ..),
    hl.slot hx (d3T_slot3 ..), smul_smul, sign_self, one_smul,
    d3T, data_eq hx, ← d3T,
    (covariance hx hz).d3T_pull _ (hh.symAt _) (hk.symAt _) (hl.symAt _)]
  rfl

end

variable [Collar.Theory]

theorem continuous_L (hh : Linked o h H) : ContinuousAt (L H) x :=
  (niceM_real.mp (nice_dT .den (Collar.nice_z _) nice_volB FG.nice_base FG.metric_base.det_ne
    (hh.nice_disk _))).continuousAt

theorem continuous_M (hh : Linked o h H) (hk : Linked p k K) : ContinuousAt (M H K) x :=
  (niceM_real.mp (nice_d2T .den (Collar.nice_z _) nice_volB FG.nice_base FG.metric_base.det_ne
    (hh.nice_disk _) (hk.nice_disk _))).continuousAt

theorem continuous_N (hh : Linked o h H) (hk : Linked o k K) (hl : Linked o l J) :
    ContinuousAt (Ward.N H K J) x :=
  (niceM_real.mp (nice_d3T .den (Collar.nice_z _) nice_volB FG.nice_base FG.metric_base.det_ne
    (hh.nice_disk _) (hk.nice_disk _) (hl.nice_disk _))).continuousAt

theorem defZ_cont : ContinuousAt defZ x := (Collar.nice_z _).smoothNear.continuousAt

variable [Dia.API]

theorem across {E : Type} [TopologicalSpace E] [T2Space E] {f g : V 4 → E}
    (hz : 0 < defZ x) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (e : ∀ y, Dia.dscale y ≠ 0 → 0 < defZ y → f y = g y) : f x = g x :=
  tendsto_nhds_unique_of_frequently_eq hf hg
    (((mem_closure_iff_frequently.mp (Dia.ddense x)).and_eventually
      (defZ_cont.eventually (lt_mem_nhds hz))).mono fun y hy => e y hy.1 hy.2)

variable [WAction.Theory]

theorem free (hh : Linked o h H) (hs : ∀ X ∈ upper, dS r 1 Plane.bg h X = 0) : Free H := by
  intro x hz
  refine across hz hh.continuous_L continuousAt_const fun y hy hz => ?_
  rw [hh.lift₁ hy hz, hs _ (mem_upper hy hz), over_zero, smul_zero]

theorem solve (hh : Linked true h H) (hk : Linked true k K) (hl : Linked false l J)
    (hs : ∀ X ∈ upper, dS r 1 Plane.bg l X + d2S r 1 Plane.bg h k X = 0) :
    PairEq H K J := by
  intro x hz
  refine across hz (hl.continuous_L.add (hh.continuous_M hk)) continuousAt_const
    fun y hy hz => ?_
  rw [Pi.add_apply, hl.lift₁ hy hz, hh.lift₂ hk hy hz, sign_false, sign_self, one_smul, one_smul,
    ← over_add, hs _ (mem_upper hy hz), over_zero]

end Linked

namespace Lens

variable {x : V 4}

theorem pair_frame {J : CM 4} (hj : IsUnit J.det) (a b : CM 4) :
    EE.pair (Jᵀ * a * J) (J⁻¹ * b * (J⁻¹)ᵀ) = EE.pair a b := by
  rw [EE.pair_eq_trace, EE.pair_eq_trace, transpose_mul, transpose_mul, transpose_transpose,
    trace_mul_cycle', ← Matrix.mul_assoc, ← Matrix.mul_assoc _ Jᵀ, ← transpose_mul,
    mul_nonsing_inv _ hj, transpose_one, one_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc J, mul_nonsing_inv _ hj, one_mul]

theorem pair_smul (r s : ℝ) (c d : ℂ) (a b : CM 4) :
    EE.pair (c • r • a) (c • s • d • b) =
      c * c * (r : ℂ) * (s : ℂ) * d * EE.pair a b := by
  simp only [EE.pair_eq_trace, transpose_smul, smul_mul_assoc, mul_smul_comm, trace_smul,
    Complex.real_smul, smul_eq_mul]
  ring

theorem pair_over [Dia.API] (hx : Dia.dscale x ≠ 0) (a b : CM 4) :
    ((defZ x) ^ 4)⁻¹ •
      EE.pair (sign true x • tilt (frame x) a) (sign true x • over x b) =
    ratio x * (((r (coord x) : ℂ) ^ 4)⁻¹ * EE.pair a b) := by
  have hj : IsUnit (cm (jacmat coord x)).det := by
    rw [cm_det]
    exact (Complex.ofReal_ne_zero.mpr (jac_ne hx)).isUnit
  have hs : (scale x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos hx).ne'
  rw [frame_eq hx, smul_tilt, over, jac_eq hx, pair_smul, sign_self, tilt, pair_frame hj,
    ← z_coord hx, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_pow, one_mul, mul_pow, _root_.mul_inv_rev]
  rw [← pow_add, show 2 + 2 = (4 : ℕ) from rfl, mul_assoc, mul_assoc ((scale x : ℂ) ^ 4),
    inv_mul_cancel_left₀ (pow_ne_zero _ hs), mul_left_comm]

/-! ## Change of variables -/

variable [Dia.API]

theorem ratio_wind (x : V 4) : ratio (Dia.wind x) = ratio x := by
  rw [ratio, scale_wind, ratio, vol_eq, vol_eq, Dia.wind, sp_tx]
  simp [sph.factor]

theorem ratio_cancel {X : V 4} (hx : Dia.valid X) :
    (Dia.density X : ℂ) * ratio (Dia.dembed X) = 1 := by
  rw [Dia.density, ratio, vol_eq, scale, Dia.dscale_dembed hx, abs_of_pos (Dia.factor_pos _),
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow]
  have h (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) : u / v * (v / u) = 1 := by field_simp
  apply h
  · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Dia.factor_pos _).ne')
  · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (sph.factor_pos _).ne')

theorem coord_dembed {X : V 4} (hx : Dia.valid X) :
    coord (Dia.dembed X) = rotateAxis X := by
  rw [coord, Dia.dcoord_dembed hx, lap_pos (by rw [Dia.dscale_dembed hx]; exact Dia.factor_pos _)]
  exact rotor_mulVec X

theorem volume_change [Collar.Theory] {f F : V 4 → ℂ}
    (hi : IntegrableOn F Dia.slab) (hc : ∀ x, 0 < defZ x → ContinuousAt F x)
    (he : ∀ x, Dia.dscale x ≠ 0 → 0 < defZ x → F x = ratio x * f (coord x)) :
    IntegrableOn f upper ∧ (∫ x in Dia.slab, F x) = 2 * ∫ X in upper, f X := by
  have hw (x) (hx : 0 < defZ x) : F (Dia.wind x) = F x := by
    refine Linked.across hx
      ((hc _ ((Dia.defZ_wind x).symm ▸ hx)).comp Dia.contDiff_wind.continuous.continuousAt)
      (hc _ hx) fun y hy hz => ?_
    rw [Function.comp_apply, he y hy hz,
      he _ (by simpa [Dia.dscale_wind]) (by simpa [Dia.defZ_wind]),
      ratio_wind, coord_wind hy]
  obtain ⟨hi, hv⟩ := Dia.integral_disk hi hw
  have e : EqOn (fun X => Dia.density X • F (Dia.dembed X)) (f ∘ rotateAxis) Dia.upper := by
    intro X hX
    change 0 < X 3 at hX
    have hx := Dia.valid_of_nonneg hX.le
    have h₁ : Dia.dscale (Dia.dembed X) ≠ 0 := by
      rw [Dia.dscale_dembed hx]; exact (Dia.factor_pos _).ne'
    have h₂ : 0 < defZ (Dia.dembed X) := by
      rw [Dia.defZ_dembed hx]; exact mul_pos (Dia.factor_pos _) hX
    dsimp only
    rw [he _ h₁ h₂, Complex.real_smul, ← mul_assoc, ratio_cancel hx, one_mul, coord_dembed hx]
    rfl
  have pre : rotateAxis ⁻¹' upper = Dia.upper := by
    ext X; simp [upper, Dia.upper, r_rotateAxis]
  have hm : MeasurableSet Dia.upper :=
    (isOpen_lt continuous_const (continuous_apply _)).measurableSet
  have h := measurePreserving_rotateAxis
  have emb := rotateAxis.measurableEmbedding
  rw [← h.integrableOn_comp_preimage emb, hv, ← h.setIntegral_preimage_emb emb f, pre,
    setIntegral_congr_fun hm e, Complex.real_smul, Complex.ofReal_ofNat]
  exact ⟨hi.congr_fun e hm, rfl⟩

end Lens

namespace Linked

variable [Collar.Theory]

theorem continuous_vote {h f : TDisk} {x} (hh : ContinuousAt h x) (hf : ContinuousAt f x)
    (hz : 0 < defZ x) : ContinuousAt (vote h f) x :=
  ((defZ_cont.pow 4).inv₀ (pow_ne_zero _ hz.ne')).smul (by
    simp only [EE.pair_eq_trace]
    have hc : Continuous (fun p : CM 4 × CM 4 => (p.1ᵀ * p.2).trace) :=
      (continuous_fst.matrix_transpose.mul continuous_snd).matrix_trace
    exact ContinuousAt.comp (f := fun y => (h y, f y)) hc.continuousAt (hh.prodMk hf))

variable [Dia.API] [WAction.Theory]

theorem bulk {h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃ H₁ H₂ H₃ H₄ P₁₂ P₁₃ P₂₃}
    (l₁ : Linked true h₁ H₁) (l₂ : Linked true h₂ H₂)
    (l₃ : Linked true h₃ H₃) (l₄ : Linked true h₄ H₄)
    (l₁₂ : Linked false p₁₂ P₁₂) (l₁₃ : Linked false p₁₃ P₁₃) (l₂₃ : Linked false p₂₃ P₂₃)
    (hi : IntegrableOn (vote H₄ (obstruction H₁ H₂ H₃ P₁₂ P₁₃ P₂₃)) Dia.slab) :
    IntegrableOn (flatO h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃) upper ∧
    tally H₁ H₂ H₃ H₄ P₁₂ P₁₃ P₂₃ =
      2 * ∫ X in upper, flatO h₁ h₂ h₃ h₄ p₁₂ p₁₃ p₂₃ X := by
  refine volume_change hi (fun x hz => continuous_vote l₄.smooth_disk.continuous.continuousAt
    ((((l₁.continuous_N l₂ l₃).add (l₁₂.continuous_M l₃)).add (l₁₃.continuous_M l₂)).add
      (l₂₃.continuous_M l₁)) hz) ?_
  intro x hx hz
  simp only [vote, obstruction, Pi.add_apply, l₁.lift₃ l₂ l₃ hx hz, l₁₂.lift₂ l₃ hx hz,
    l₁₃.lift₂ l₂ hx hz, l₂₃.lift₂ l₁ hx hz, l₄.chart x hx, sign_false, one_mul,
    ← smul_add, ← over_add, pair_over hx]
  rfl

end Linked

namespace Lens

/-! ## Rapid fields through the horizon

On either sheet the inverse scale squared is polynomial in the flat coordinates.
By the chain rule, to differentiate a pulled-back rapid function we pull back
its derivative multiplied by this polynomial (and contract with a smooth
frame numerator). This can be iterated to get smoothness by induction;
differentiability through the horizon itself uses the same weight on
the undifferentiated function.
-/

def weight (X : V 4) : ℝ :=
  X 0 ^ 2 + Dia.quad X ^ 2

theorem temp_weight : HasTemperateGrowth weight := by
  have h (i) : HasTemperateGrowth (fun X : V 4 => X i) :=
    (ContinuousLinearMap.proj i : V 4 →L[ℝ] ℝ).hasTemperateGrowth
  unfold weight
  simp only [Dia.quad, mulVec, dotProduct, div_eq_mul_inv]
  have h₁ (i) : HasTemperateGrowth (fun X : V 4 => ∑ j, ESU.eta i j * X j) :=
    .sum fun j _ => (HasTemperateGrowth.const _).mul (h j)
  have h₂ : HasTemperateGrowth (fun X : V 4 => ∑ i, X i * ∑ j, ESU.eta i j * X j) :=
    .sum fun i _ => (h i).mul (h₁ i)
  exact ((h 0).pow _).add ((((HasTemperateGrowth.const _).add h₂).mul (.const _)).pow _)

variable {x : V 4}

theorem weight_eq [Dia.API] (hx : Dia.dscale x ≠ 0) :
    weight (Dia.dcoord x) = (Dia.dscale x ^ 2)⁻¹ := by
  rw [← sq_abs, ← Dia.factor_dcoord hx, Dia.factor, inv_pow, inv_inv,
    Real.sq_sqrt (by positivity)]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : V 4 → E}

def sheet (b : Bool) (f : V 4 → E) (x : V 4) : E :=
  if Dia.dscale x ≠ 0 ∧ lap x = b then f (Dia.dcoord x) else 0

def spend (f : V 4 → E) (X : V 4) : E :=
  weight X • f X

theorem rapid_spend [SchAPI] (hf : Rapid f) : Rapid (spend f) :=
  (rapOp_bilin_left (ContinuousLinearMap.lsmul ℝ ℝ) temp_weight).rapid hf

variable [Dia.API] [SchAPI]

open Asymptotics in
theorem sheet_zero (hf : Rapid f) (b : Bool) (hx : Dia.dscale x = 0) :
    HasFDerivAt (sheet b f) (0 : V 4 →L[ℝ] E) x := by
  have hh : (fun y => Dia.dscale y ^ 2) =o[𝓝 x] fun y => y - x := by
    have h := ((Dia.contDiff_dscale.differentiable (by simp) x).hasFDerivAt.pow 2)
    rw [hasFDerivAt_iff_isLittleO] at h
    simpa [hx] using h
  have h0 : sheet b f x = 0 := by simp [sheet, hx]
  rw [hasFDerivAt_iff_isLittleO]
  simp only [h0, _root_.zero_apply, sub_zero]
  refine IsBigO.trans_isLittleO (.of_bound (spn 0 (spend f)) (.of_forall fun y => ?_)) hh
  rw [sheet, mul_comm]
  split
  · rename_i hy
    have he : Dia.dscale y ^ 2 • spend f (Dia.dcoord y) = f (Dia.dcoord y) := by
      rw [spend, weight_eq hy.1, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hy.1), one_smul]
    rw [← he, norm_smul]
    exact mul_le_mul_of_nonneg_left ((rapid_spend hf).norm_le _ _) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (spn_nonneg ..)

def applyFrame : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

omit [Dia.API] [SchAPI] in
theorem applyFrame_apply (A : Mat 4 4) (X : V 4) : applyFrame A X = A *ᵥ X := rfl

theorem deriv_sheet {L : V 4 → Mat 4 4}
    (hl : ∀ x, Dia.dscale x ≠ 0 → Dia.dscale x • Dia.dlor x = L x)
    (hf : Rapid f) (b : Bool) (x : V 4) :
    HasFDerivAt (sheet b f)
      ((sheet b (spend (fderiv ℝ f)) x).comp (applyFrame (L x))) x := by
  rw [sheet]
  by_cases hx : Dia.dscale x = 0
  · simpa [hx] using sheet_zero hf b hx
  by_cases hb : lap x = b
  swap
  · rw [ite_eq_right (fun h => hb h.2), ContinuousLinearMap.zero_comp]
    refine (hasFDerivAt_const (0 : E) x).congr_of_eventuallyEq ((eventually_lap hx).mono ?_)
    exact fun y hy => by simp [sheet, hy, hb]
  rw [ite_eq_left ⟨hx, hb⟩, ← hl x hx]
  have hd := ((hf.smooth.differentiable (by simp) (Dia.dcoord x)).hasFDerivAt.comp x
    ((Dia.contDiffAt_dcoord hx).differentiableAt (by simp)).hasFDerivAt)
  have he : (spend (fderiv ℝ f) (Dia.dcoord x)).comp
          (applyFrame (Dia.dscale x • Dia.dlor x)) =
        (fderiv ℝ f (Dia.dcoord x)).comp (fderiv ℝ Dia.dcoord x) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [spend, weight_eq hx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← jacmat_mulVec, Dia.jac_dcoord hx, applyFrame_apply, smul_mulVec, smul_mulVec,
      _root_.smul_apply, map_smul, map_smul, smul_smul, pow_two,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  rw [he]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lap hx, eventually_regular hx] with y hy h
  simp [sheet, hy, h, hb]

theorem smooth_sheet (hf : Rapid f) (b : Bool) : ContDiff ℝ ∞ (sheet b f) := by
  obtain ⟨L, hs, hl⟩ := Dia.smooth_lor_num
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (deriv_sheet hl hf b x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (deriv_sheet hl hf b x).differentiableAt, by simp, ?_⟩
    rw [funext (fun x => (deriv_sheet hl hf b x).fderiv)]
    exact (ih (rapid_spend hf.fderiv)).clm_comp
      (applyFrame.contDiff.comp (contDiff_infty.mp hs n))

/-- Smooth two-sheet compactification of a Schwartz field with even *projective*
parity; no mirror parity is needed. -/
theorem wrap {h : Field4} (hh : Rapid h) (hs : ∀ X, (h X).IsSymm) :
    ∃ H, Linked false h H := by
  obtain ⟨L, hl, he⟩ := Dia.smooth_lor_num
  let g (b : Bool) := spend (h ∘ applyFrame (turn b))
  let lift (b : Bool) (x : V 4) := tilt (turn b * L x) (sheet b (g b) x)
  have hg (b) : Rapid (g b) := by
    have hi : LeftInverse (applyFrame (turn b)ᵀ) (applyFrame (turn b)) := fun X => by
      rw [applyFrame_apply, applyFrame_apply, mulVec_mulVec, turn_transpose_mul, one_mulVec]
    exact rapid_spend (hh.comp_inj hi.injective)
  have hc (b) : ContDiff ℝ ∞ (lift b) :=
    smooth_tilt.comp (f := fun x => (turn b * L x, sheet b (g b) x))
      (((contDiff_const (c := turn b)).matrix_mul hl).prodMk (smooth_sheet (hg b) b))
  refine ⟨_, hh.smooth, hs, (hc false).add (hc true), fun x hx => ?_⟩
  have run : lift (lap x) x = tilt (frame x) (h (coord x)) := by
    dsimp only [lift, g]
    rw [← he x hx, sheet, ite_eq_left ⟨hx, rfl⟩, spend, weight_eq hx,
      mul_smul_comm, smul_tilt, (lin_tilt _).map_smul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hx), one_smul, frame, negate_tilt]
    rfl
  have stop (b) (hb : lap x ≠ b) : lift b x = 0 := by simp [lift, sheet, hb, tilt_zero]
  rw [sign_false, one_smul, ← run]
  cases a : lap x
  · rw [stop true (by simp [a]), add_zero]
  · rw [stop false (by simp [a]), zero_add]

theorem fast [Collar.Theory] {h : Field4} {a} (hh : Rapid h) (hs : ∀ X, (h X).IsSymm)
    (ht : ∀ X i, h X 0 i = 0) (he : ∀ u Y, h (pt (-u) Y) = h (pt u Y))
    (hf : ∀ Y, h (pt 0 Y) = embed (fWall a Y)) :
    ∃ H, Gentle H ∧ PEven H ∧ corner H = 0 ∧ Linked false h H ∧ wallOf H a := by
  obtain ⟨H, hH⟩ := wrap hh hs
  obtain ⟨hg, hc⟩ := hH.gentle_even fun Y => .of_forall fun u => ⟨he u Y, ht _⟩
  exact ⟨H, hg, hH.deckEven, hc, hH, hH.wallOf_of hf⟩

end Lens

end

namespace Lens

/-! ## Flat-chart wall integral -/

def fold (Y : V 3) : ℝ := Dia.wallScale (Dia.wallEmbed Y)

def bridge (Y : V 3) : Mat 3 3 := Dia.wallLor (Dia.wallEmbed Y)

/-- Corner in flat coordinates. -/
def crest (H : TDisk) (Y : V 3) : CM 3 :=
  fold Y ^ 3 • tilt (bridge Y)⁻¹ (corner H (Dia.wallEmbed Y))

theorem edge_wind (p : cyl) : edge (Dia.wallWind p) = edge p := by
  have he : (Dia.wallWind p).2.1 = -p.2.1 := rfl
  simp only [edge, Collar.proj, Collar.nn, he, neg_vecMulVec, vecMulVec_neg, neg_neg]

variable [Dia.API]

theorem fold_pos (Y) : 0 < fold Y := by
  rw [fold, Dia.wallScale_wallEmbed]
  exact Dia.factor_pos _

theorem continuous_fold : Continuous fold :=
  Dia.cm_wallScale.continuous.comp Dia.cd_wallEmbed.continuous

theorem bridge_unit (Y) : IsUnit (bridge Y).det := by
  rw [bridge, Dia.det_wallLor (fold_pos Y).ne']
  simp

theorem continuous_bridge : Continuous bridge :=
  continuous_iff_continuousAt.mpr fun Y =>
    (Dia.cmAt_wallLor (fold_pos Y).ne').continuousAt.comp Dia.cd_wallEmbed.continuous.continuousAt

theorem crest_slice (H : TDisk) (Y : V 3) :
    tilt (bridge Y) (crest H Y) = fold Y ^ 3 • corner H (Dia.wallEmbed Y) := by
  rw [crest, (lin_tilt _).map_smul, tilt_tilt, nonsing_inv_mul _ (bridge_unit Y), one_tilt]

theorem crest_eq {c : V 3 → CM 3} {H : TDisk} (hc : CornerLift false c H) : crest H = c := by
  funext Y
  rw [crest, hc _ (fold_pos Y).ne', touch, Dia.wallMap_wallEmbed, sign_false, width_zero, ← fold,
    abs_of_pos (fold_pos Y), one_mul, Complex.ofReal_inv, inv_pow, tilt_smul, tilt_tilt]
  change fold Y ^ 3 • (((fold Y : ℂ) ^ 3)⁻¹) • tilt (bridge Y * (bridge Y)⁻¹) (c Y) = c Y
  rw [mul_nonsing_inv _ (bridge_unit Y), one_tilt, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, Complex.coe_smul, smul_smul, mul_inv_cancel₀, one_smul]
  exact pow_ne_zero _ (fold_pos Y).ne'

omit [Dia.API] in
theorem crest_zero {H : TDisk} (hc : corner H = 0) : crest H = 0 := by
  funext Y
  rw [crest, hc, Pi.zero_apply, tilt_zero, smul_zero]
  rfl

section

variable [GreenTheory] {H : TDisk}

theorem crest_tf (hh : Gentle H) (Y) : tr (crest H Y) = 0 := by
  rw [← tilt_trace (fold_pos Y).ne', ← bridge, crest_slice, Matrix.mul_smul, trace_smul,
    GreenTheory.corner_tf hh, smul_zero]

theorem continuous_crest (hh : Gentle H) : Continuous (crest H) := by
  have hc : Continuous fun Y => (bridge Y)⁻¹ :=
    continuous_iff_continuousAt.mpr fun Y =>
      (continuousAt_matrix_inv _ (by
        rw [show Ring.inverse = ((·)⁻¹ : ℝ → ℝ) from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ (bridge_unit Y).ne_zero)).comp continuous_bridge.continuousAt
  have h := (smooth_tilt (k := ∞)).continuous.comp
    (hc.prodMk ((GreenTheory.corner_cont hh).comp Dia.cd_wallEmbed.continuous))
  exact (continuous_fold.pow 3).smul h

theorem wall_change {a : V 3 → CM 3} {T : TDisk}
    (hh : Gentle H) (eh : PEven H) (ht : Gentle T) (et : PEven T) (wt : wallOf T a) :
    (∫ p, charge (corner H) (wall T) p ∂Dia.wallVol) =
      2 * ∫ Y, dot (crest H Y) (fWall a Y) := by
  have hw (p) : charge (corner H) (wall T) (Dia.wallWind p) = charge (corner H) (wall T) p := by
    rw [charge, GreenTheory.corner_deck hh eh, GreenTheory.wall_deck ht et, edge_wind]
    rfl
  have he (Y) :
      Dia.factor (packQ Y 0) ^ 3 • charge (corner H) (wall T) (Dia.wallEmbed Y) =
      dot (crest H Y) (fWall a Y) := by
    rw [charge, wt _ (fold_pos Y), Dia.wallMap_wallEmbed,
      ← tilt_charge (fold_pos Y).ne', ← bridge, crest_slice, fold, Dia.wallScale_wallEmbed,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, trace_smul]
  rw [(Dia.integral_wall (GreenTheory.integrable_charge hh ht) hw).2,
    Complex.real_smul, Complex.ofReal_ofNat, funext he]

end

/-! ## Control of the corner at null infinity

The fold cubed is integrable (it is the Jacobian). Consequently even after
losing two powers from the frame the corner belongs to L² with a loss
of half a power.
-/

theorem integrable_fold : Integrable (fun Y => fold Y ^ 3) := by
  have : IsFiniteMeasure Dia.wallVol := by unfold Dia.wallVol; infer_instance
  simpa [fold, Dia.wallScale_wallEmbed] using
    (Dia.integral_wall (integrable_const (1 : ℝ)) (fun _ => rfl)).1

def belt : Set cyl := Icc (-π) π ×ˢ univ

omit [Dia.API] in
theorem compact_belt : IsCompact belt := isCompact_Icc.prod isCompact_univ

theorem belt_mem (Y) : Dia.wallEmbed Y ∈ belt := by
  refine ⟨?_, trivial⟩
  change Dia.dembed (packQ Y 0) 0 ∈ _
  rw [Dia.dembed_time]
  exact abs_le.mp (Dia.stamp_mem _).le

theorem fold_bound : ∃ C, ∀ Y, fold Y * (1 + ‖Y‖) ≤ C := by
  let num (p : cyl) := imQ (Dia.dnumer (cylMap p))
  have hc : Continuous cylMap :=
    continuous_fst.tx (continuous_subtype_val.comp continuous_snd)
  have hn : Continuous num :=
    continuous_pi fun i => (continuous_apply i.castSucc).comp
      (Dia.contDiff_dnumer.continuous.comp hc)
  obtain ⟨C, hC⟩ := compact_belt.exists_bound_of_continuousOn
    (Dia.cm_wallScale.continuous.add hn.norm).continuousOn
  refine ⟨C, fun Y => ?_⟩
  have he : (fold Y)⁻¹ • num (Dia.wallEmbed Y) = Y := Dia.wallMap_wallEmbed Y
  have hen := congrArg norm he
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (fold_pos Y).le] at hen
  rw [← hen, mul_add, mul_one, mul_inv_cancel_left₀ (fold_pos Y).ne']
  exact le_trans (le_abs_self _) (hC _ (belt_mem Y))

variable [GreenTheory] {H : TDisk}

theorem crest_est (hh : Gentle H) :
    ∃ D, 0 ≤ D ∧ ∀ Y, ‖crest H Y‖ ≤ fold Y ^ 3 * ((1 + ‖Y‖) ^ 2 * D) := by
  have hc := (smooth_tilt (k := ∞)).continuous.comp
    (continuous_fst.prodMk ((GreenTheory.corner_cont hh).comp continuous_snd))
  obtain ⟨D, hD⟩ := ((isCompact_closedBall (0 : Mat 3 3) 1000).prod compact_belt)
    |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|D|, abs_nonneg D, fun Y => ?_⟩
  set r := 1 + ‖Y‖
  have hr : 0 < r := by unfold r; positivity
  have hj : r⁻¹ • (bridge Y)⁻¹ ∈ Metric.closedBall (0 : Mat 3 3) 1000 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_comm]
    have h := Dia.wallLor_bound (fold_pos Y).ne'
    rw [Dia.wallMap_wallEmbed] at h
    exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) h
  have ht : ‖tilt (r⁻¹ • (bridge Y)⁻¹) (corner H (Dia.wallEmbed Y))‖ ≤ |D| :=
    (hD (_, _) ⟨hj, belt_mem Y⟩).trans (le_abs_self D)
  rw [smul_tilt, inv_pow, norm_smul, norm_inv,
    Real.norm_of_nonneg (sq_nonneg r), inv_mul_le_iff₀ (by positivity)] at ht
  rw [crest, norm_smul, Real.norm_of_nonneg (pow_nonneg (fold_pos Y).le _)]
  exact mul_le_mul_of_nonneg_left ht (pow_nonneg (fold_pos Y).le _)

theorem crest_bound (hh : Gentle H) : ∃ D, ∀ Y, ‖crest H Y‖ ≤ D := by
  obtain ⟨C, hc⟩ := fold_bound
  obtain ⟨D, hd, he⟩ := crest_est hh
  refine ⟨C ^ 3 * D, fun Y => (he Y).trans ?_⟩
  rw [← mul_assoc]
  gcongr
  refine le_trans ?_ (pow_le_pow_left₀
    (mul_nonneg (fold_pos Y).le (by positivity)) (hc Y) 3)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide))
    (pow_nonneg (fold_pos Y).le _)

theorem crest_half (hh : Gentle H) :
    Integrable (fun Y => ‖crest H Y‖ ^ 2 / (1 + ‖Y‖)) := by
  obtain ⟨C, hc⟩ := fold_bound
  obtain ⟨D, -, he⟩ := crest_est hh
  have hm := ((continuous_crest hh).norm.pow 2).div
    (continuous_const.add continuous_id.norm) (fun Y => (by positivity : (1 + ‖Y‖) ≠ 0))
  refine (integrable_fold.mul_const (C ^ 3 * D ^ 2)).mono' hm.aestronglyMeasurable
    (.of_forall fun Y => ?_)
  have hp := fold_pos Y
  change ‖‖crest H Y‖ ^ 2 / (1 + ‖Y‖)‖ ≤ fold Y ^ 3 * _
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (he Y) 2
    _ = fold Y ^ 3 * ((fold Y * (1 + ‖Y‖)) ^ 3 * D ^ 2) * (1 + ‖Y‖) := by ring
    _ ≤ _ := by gcongr; exact hc _

end Lens

namespace Lens

/-! ## Wall Fourier normalization -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem test_rapid {s : Set E} {f : E → F} (hf : Test s f) : Rapid f :=
  rapid_of_compact hf.smooth hf.compact

theorem rapid_matrix {n : ℕ} {f : E → CM n} :
    Rapid f ↔ ∀ i j, Rapid (fun x => f x i j) :=
  (rapid_pi_iff (f := fun x i j => f x i j)).trans (forall_congr' fun _ => rapid_pi_iff)

def cab : ℂ := (sftConst (V 3) : ℂ)⁻¹

def fft (f : V 3 → ℂ) (Y : V 3) := ∫ p, cis (p ⬝ᵥ Y) * f p

theorem cab_sq : cab ^ 2 = (2 * (π : ℂ)) ^ 3 := by
  rw [cab, ← Complex.ofReal_inv, ← Complex.ofReal_pow, sftConst, inv_pow (√(2 * π)), inv_inv,
    pow_right_comm, Real.sq_sqrt (by positivity)]
  simp

theorem fft_eq (f : V 3 → ℂ) (Y : V 3) : fft f Y = cab * SFT f (-Y) := by
  have hc : (sftConst (V 3) : ℂ) ≠ 0 := by unfold sftConst; rw [Complex.ofReal_ne_zero]; positivity
  rw [SFT, cab, inv_mul_cancel_left₀ hc]
  simp only [fft, cis, pairing_pi, neg_dotProduct, Complex.ofReal_neg, neg_mul_neg,
    dotProduct_comm Y]

theorem rapid_fft [SchAPI] {f : V 3 → ℂ} (hf : Rapid f) : Rapid (fft f) := by
  rw [funext (fft_eq f)]
  exact hf.isft.smul cab

theorem fft_parseval [SchAPI] {f g : V 3 → ℂ} (hf : Rapid f) (hg : Rapid g) :
    (∫ Y, fft f Y * fft g Y) = (2 * (π : ℂ)) ^ 3 * ∫ p, f p * g (-p) := by
  have he (Y) :
      fft f (-Y) * fft g (-Y) = (2 * (π : ℂ)) ^ 3 * (SFT f Y * SFT g Y) := by
    rw [fft_eq, fft_eq, neg_neg, mul_mul_mul_comm, ← sq, cab_sq]
  rw [← integral_neg_eq_self, funext he, integral_const_mul, hf.integral_SFT hg.sft, hg.SFT_SFT]

variable {a b : V 3 → CM 3}

theorem integrable_wave (ha : Rapid a) (Y : V 3) :
    Integrable (fun p => cis (p ⬝ᵥ Y) • a p) :=
  ha.integrable.mono
    (((continuous_cis.comp (continuous_id.dotProduct continuous_const)).smul ha.continuous)
      |>.aestronglyMeasurable)
    (.of_forall fun p => by rw [norm_smul, norm_cis, one_mul])

theorem fWall_entry (ha : Rapid a) (Y : V 3) (i j) :
    fWall a Y i j = fft (fun p => a p i j) Y :=
  ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.integral_comp_comm
    (integrable_wave ha Y)).symm

theorem rapid_wall [SchAPI] (ha : Rapid a) : Rapid (fWall a) := by
  rw [rapid_matrix]
  intro i j
  simp_rw [fWall_entry ha]
  exact rapid_fft (rapid_matrix.mp ha i j)

theorem wall_add (ha : Rapid a) (hb : Rapid b) : fWall (a + b) = fWall a + fWall b := by
  funext Y
  simp only [fWall, Pi.add_apply, smul_add]
  exact integral_add (integrable_wave ha _) (integrable_wave hb _)

theorem wall_zero : fWall 0 = 0 := by funext Y; simp [fWall]

def signPair (i j : Fin 3) : ℂ := arr3 (-1) 1 1 i * arr3 (-1) 1 1 j

theorem dot_eq (a b : CM 3) : dot a b = ∑ i, ∑ j, signPair i j * (a i j * b j i) := by
  rw [dot, tr, ← Matrix.mul_assoc, trace, ceta3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, mul_diagonal, signPair]
  ring

variable [SchAPI]

theorem integral_dot (ha : Rapid a) (hb : Rapid b) :
    (∫ x, dot (a x) (b x)) = ∑ i, ∑ j, signPair i j * ∫ x, a x i j * b x j i := by
  have hi (i j) : Integrable (fun x => signPair i j * (a x i j * b x j i)) :=
    ((rapid_matrix.mp ha i j).mul (rapid_matrix.mp hb j i)).integrable.const_mul _
  simp_rw [dot_eq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem wall_parseval (ha : Rapid a) (hb : Rapid b) :
    (∫ Y, dot (fWall a Y) (fWall b Y)) =
    (2 * (π : ℂ)) ^ 3 * ∫ p, dot (a p) (b (-p)) := by
  rw [integral_dot (rapid_wall ha) (rapid_wall hb), integral_dot ha hb.reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [fWall_entry ha, fWall_entry hb]
  rw [fft_parseval (rapid_matrix.mp ha i j) (rapid_matrix.mp hb j i), mul_left_comm]

end Lens

namespace Lens

/-! ## Wall exchange by probes -/

def reply (a : V 3 → CM 3) (p : V 3) :=
  (3 : ℂ)⁻¹ • response p (a p)

def readout (H : TDisk) (a : V 3 → CM 3) :=
  ∫ Y, dot (crest H Y) (fWall a Y)

/-- Probe identity, testing against any gentle even solution with Schwartz wall data. -/
structure Probe (a c : V 3 → CM 3) : Prop where
  rapid : Rapid a
  integrable {b} (hb : Rapid b) : Integrable (fun p => dot (b p) (c (-p)))
  test {b H} (hb : Rapid b)
    (hh : Gentle H) (eh : PEven H) (fh : Free H) (wh : wallOf H b) :
    readout H a = (2 * (π : ℂ)) ^ 3 * ∫ p, dot (b p) (c (-p))

def Returns (a : V 3 → CM 3) := Probe a (reply a)

variable {H : TDisk} {a b c d : V 3 → CM 3}

theorem integrable_dot (ha : Continuous a) (h : ∃ D, ∀ x, ‖a x‖ ≤ D) (hb : Rapid b) :
    Integrable (fun x => dot (a x) (b x)) := by
  obtain ⟨D, h⟩ := h
  obtain ⟨C, hc, he⟩ := bil_pair.bounded.bound
  refine (hb.integrable.norm.const_mul (C * D)).mono' ?_ (.of_forall fun x => ?_)
  · have h := (bil_pair.contDiff (n := ∞)).continuous.comp (ha.prodMk hb.continuous)
    exact h.aestronglyMeasurable
  · refine (he _ _).trans ?_
    gcongr
    exact h _

variable [Dia.API] [GreenTheory] [SchAPI]

theorem integrable_readout (hh : Gentle H) (ha : Rapid a) :
    Integrable (fun Y => dot (crest H Y) (fWall a Y)) :=
  integrable_dot (continuous_crest hh) (crest_bound hh) (rapid_wall ha)

theorem readout_add (hh : Gentle H) (ha : Rapid a) (hb : Rapid b) :
    readout H (a + b) = readout H a + readout H b := by
  simp only [readout, wall_add ha hb, Pi.add_apply, dot_add]
  exact integral_add (integrable_readout hh ha) (integrable_readout hh hb)

theorem Probe.add (ha : Probe a c) (hb : Probe b d) : Probe (a + b) (c + d) where
  rapid := ha.rapid.add hb.rapid
  integrable hf := by
    simp only [Pi.add_apply, dot_add]
    exact (ha.integrable hf).add (hb.integrable hf)
  test hf hh eh fh wh := by
    simp only [Pi.add_apply, dot_add]
    rw [readout_add hh ha.rapid hb.rapid, ha.test hf hh eh fh wh, hb.test hf hh eh fh wh,
      integral_add (ha.integrable hf) (hb.integrable hf), mul_add]

theorem Returns.add (ha : Returns a) (hb : Returns b) : Returns (a + b) := by
  have h : reply (a + b) = reply a + reply b := by
    funext p; simp only [Pi.add_apply, reply, response_add, smul_add]
  rw [Returns, h]
  exact Probe.add ha hb

theorem probe_of_solution (ha : Rapid a) (hc : Rapid c) {T : TDisk}
    (ht : Gentle T) (et : PEven T) (ft : Free T) (wt : wallOf T a)
    (ct : crest T = fWall c) : Probe a c where
  rapid := ha
  integrable hb := integrable_dot hb.continuous ⟨_, hb.norm_le 0⟩ hc.reflect
  test := by
    intro b H hb hh eh fh wh
    have h := GreenTheory.green hh ht fh ft
    rw [wall_change hh eh ht et wt, wall_change ht et hh eh wh, ct] at h
    rw [readout, mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h, ← wall_parseval hb hc]
    simp_rw [dot_comm (fWall c _)]

theorem probe_of_zero (ha : Rapid a) {T : TDisk}
    (ht : Gentle T) (et : PEven T) (ft : Free T) (wt : wallOf T a)
    (ct : corner T = 0) : Probe a 0 :=
  probe_of_solution ha rapid_zero ht et ft wt (by rw [wall_zero, crest_zero ct])

omit [SchAPI] in
theorem probe_trace (ha : Rapid a) {g : V 3 → ℂ} (he : ∀ p, a p = g p • ceta3) :
    Probe a 0 where
  rapid := ha
  integrable _ := by simp
  test := by
    intro b H hb hh eh fh wh
    have hw (Y) : fWall a Y = fft g Y • ceta3 := by
      unfold fWall fft
      simp_rw [he, smul_smul, integral_smul_const]
    simp [readout, hw, dot_smul, dot_eta, crest_tf hh]

omit [SchAPI] in
theorem Returns.exchange (ha : Returns a) (hb : Rapid b)
    (hH : Gentle H) (eH : PEven H) (hF : Free H) (wH : wallOf H b)
    {T : TDisk} (hT : Gentle T) (eT : PEven T) (wT : wallOf T a) :
    (∫ x, charge (corner H) (wall T) x ∂Dia.wallVol) =
      (2 * (2 * (π : ℂ)) ^ 3 / 3) * ∫ p, dot (b p) (response p (a (-p))) := by
  rw [wall_change hH eH hT eT wT, ← readout, Probe.test ha hb hH eH hF wH]
  simp only [reply, response_neg, dot_smul, integral_const_mul]
  ring

end Lens

namespace Lens

/-! ## Gauge probes -/

section

open Cal Ext WAction
open Ext.EE.Spot

theorem dz_r (X) : dz ℂ r X = Pi.single 0 1 := by
  funext i
  rw [dz, D_map (nice_r _)]
  unfold r
  rw [D_proj, Pi.single_apply, apply_ite (algebraMap ℝ ℂ), map_one, map_zero]

theorem dm_bg (X) : dm Plane.bg X = 0 := dm_const _ _

theorem vol_plane (X) : IsVolumeAt Plane.bg 1 X := by
  refine ⟨nice_const _, .of_forall fun Y i => ?_⟩
  rw [dm_bg, EE.linVol]
  simp [EE.pair]
  exact D_const _ _

theorem hess_plane (X) : hessZ r Plane.bg X = 0 := by
  ext i j
  simp [hessZ, ddz, dz_r, D_const, christ, dm_bg, EE.christ]

theorem ricci_plane (X) : ricci Plane.bg X = 0 := by
  have h : ddm Plane.bg X = 0 := ddm_const _ _
  rw [ricci, dm_bg, h]
  ext i j
  simp [EE.ricci, EE.contract, EE.riemannUp, EE.curl, EE.wedge, EE.dChrist, EE.linChrist, EE.christ]

theorem base_eq [WAction.Theory] : T .den r 1 Plane.bg = 0 := by
  funext X
  have h : WAction.N r Plane.bg X = 0 := by
    rw [(Theory.regular (Fintype.card_fin _) (nice_r X) (metric_plane X)).N_conformal,
      ricci_plane, hess_plane, dz_r, Plane.bg, eta_inv]
    simp [EE.pair, Plane.eta]
  rw [convert_T _ _ _ (Fintype.card_fin _) (metric_plane X).isMetric,
    h, Raw.convertOut_zero]
  rfl

def bend (Vf : V 4 → CV 4) : Field4 := wLie .ric Vf 0 Plane.bg

theorem bend_free [WAction.Theory] {Vf : V 4 → CV 4}
    (hv : ContDiff ℝ ∞ Vf) (he : ∀ X, Vf X 0 = 0)
    (X) (hx : X ∈ upper) : dS r 1 Plane.bg (bend Vf) X = 0 := by
  have int := Theory.interior (Fintype.card_fin _) (nice_r X) (metric_plane X)
    (ne_of_gt (show 0 < r X from hx))
  have mot := int.motion (vol_plane X) (niceV_real.mpr (.of_contDiff hv))
    (a := 0) (nice_const _) (.of_forall fun Y => by simp [dz_r, he])
  have h : dm (0 : Field4) X = 0 := dm_const _ _
  rw [dS, bend, ← mot.lie_T, base_eq]
  ext i j
  simp [wLie, lieDen, h, EE.lieDen]

def sg : CV 4 := arr4 1 (-1) 1 1

theorem sg_self (i) : sg i * sg i = 1 := by
  fin_cases i <;> simp [sg]

theorem bend_entry (Vf : V 4 → CV 4) (X i j) :
    bend Vf X i j =
      sg j * D i (fun x => Vf x j) X + sg i * D j (fun x => Vf x i) X := by
  have he : Plane.bg X = diagonal sg := rfl
  simp [bend, wLie, lieCov, EE.lieCov, dm_bg, he, diagonal_apply, dv, mul_comm,
    Finset.sum_add_distrib]

theorem symm_bend (Vf : V 4 → CV 4) (X) : (bend Vf X).IsSymm :=
  .ext fun i j => by rw [bend_entry, bend_entry, add_comm]

theorem rapid_bend {Vf : V 4 → CV 4} (hv : ∀ i, Rapid (fun X => Vf X i)) :
    Rapid (bend Vf) := by
  rw [rapid_matrix]
  intro i j
  simp_rw [bend_entry]
  exact ((hv j).fderiv_apply _ |>.smul (sg j)).add ((hv i).fderiv_apply _ |>.smul (sg i))

theorem D_fft [SchAPI] {f : V 3 → ℂ} (hf : Rapid f) (i : Fin 3) (Y) :
    D i (fft f) Y = fft (fun p => Complex.I * (p i : ℂ) * f p) Y := by
  have hd := ((hf.sft.smooth.differentiable (by simp) (-Y)).hasFDerivAt.comp Y
    ((hasFDerivAt_id (𝕜 := ℝ) Y).neg)).const_smul cab
  change fderiv ℝ (fft f) Y (Pi.single i 1) = _
  have e : fft f = cab • ((SFT f) ∘ Neg.neg) := funext (fft_eq f)
  rw [e, hd.fderiv, fft_eq]
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, hf.fderiv_SFT]
  simp [pairing_pi]

def stripe : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def pilot (v : V 3 → CV 3) (X : V 4) : CV 4 :=
  Fin.cons 0 fun j => (sg j.succ * -Complex.I) *
    ((stripe (r X) : ℂ) * fft (fun p => v p j) (y X))

def gradient (v : V 3 → CV 3) (p : V 3) : CM 3 :=
  vecMulVec (vec p) (v p) + vecMulVec (v p) (vec p)

variable {v : V 3 → CV 3}

theorem pilot_zero (X : V 4) : pilot v X 0 = 0 := rfl

theorem ry_injective : Injective (lin_r.prod lin_y).clm :=
  LeftInverse.injective (g := uncurry pt) pt_r_y

variable [SchAPI]

theorem rapid_pilot (hv : Rapid v) (i) : Rapid (fun X => pilot v X i) := by
  have hr := (rapid_of_compact stripe.contDiff stripe.hasCompactSupport).post Complex.ofRealCLM
  cases i using Fin.cases with
  | zero => exact rapid_zero
  | succ j =>
    simp only [pilot, Fin.cons_succ]
    exact ((hr.tensor_mul (rapid_fft (rapid_pi_iff.mp hv j))).comp_inj ry_injective).smul
      (sg j.succ * -Complex.I)

theorem rapid_pv (hv : Rapid v) (i j : Fin 3) :
    Rapid (fun p => (p i : ℂ) * v p j) :=
  (rapid_pi_iff.mp hv j).temp_mul
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : V 3 →L[ℝ] ℝ) |>.hasTemperateGrowth)

omit [SchAPI] in
theorem gradient_entry (p i j) :
    gradient v p i j = (p i : ℂ) * v p j + (p j : ℂ) * v p i := by
  rw [mul_comm (p j : ℂ)]
  rfl

theorem rapid_gradient (hv : Rapid v) : Rapid (gradient v) := by
  rw [rapid_matrix]
  intro i j
  simp_rw [gradient_entry]
  exact (rapid_pv hv i j).add (rapid_pv hv j i)

omit [SchAPI] in
theorem fft_add {f g : V 3 → ℂ} (hf : Rapid f) (hg : Rapid g) (Y) :
    fft (fun p => f p + g p) Y = fft f Y + fft g Y := by
  have hi {f : V 3 → ℂ} (h : Rapid f) : Integrable (fun p => cis (p ⬝ᵥ Y) * f p) :=
    h.integrable.mono
      (((continuous_cis.comp (continuous_id.dotProduct continuous_const)).mul h.continuous)
        |>.aestronglyMeasurable)
      (.of_forall fun p => by rw [norm_mul, norm_cis, one_mul])
  simp only [fft, mul_add]
  exact integral_add (hi hf) (hi hg)

omit [SchAPI] in
theorem fft_mul (f : V 3 → ℂ) (c : ℂ) (Y) :
    fft (fun p => c * f p) Y = c * fft f Y := by
  simp only [fft, ← integral_const_mul]
  simp only [mul_left_comm _ c]

theorem pilot_D (hv : Rapid v) {X} (hx : |r X| < 1) (j : Fin 3) (i : Fin 4) :
    sg j.succ * D i (fun x => pilot v x j.succ) X =
      Fin.cons (α := fun _ => ℂ) 0 (fun k : Fin 3 => fft (fun p => (p k : ℂ) * v p j) (y X)) i := by
  have ny : niceV y X := fun j => nice_proj _
  have hf := rapid_pi_iff.mp hv j
  have nf := nice_real.mpr (SmoothNear.of_contDiff (x := y X) (rapid_fft hf).smooth)
  have hh := nice_real.mpr (SmoothNear.of_contDiff (x := X) (rapid_pilot hv j.succ).smooth)
  have he : (fun x => pilot v x j.succ) =ᶠ[𝓝 X]
      (fun x => (sg j.succ * -Complex.I) * fft (fun p => v p j) (y x)) := by
    have hc := (nice_r X).smoothNear.continuousAt.abs
    filter_upwards [hc.eventually (gt_mem_nhds hx)] with x hx
    have h : r x ∈ Metric.closedBall 0 stripe.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.le
    simp [pilot, stripe.one_of_mem_closedBall h]
  rw [D_congr hh he, D_const_mul _ (nf.comp ny), D_comp nf ny]
  have hyd (k) : D i (fun x => y x k) X = if i = k.succ then 1 else 0 := D_proj _ _
  simp_rw [hyd]
  cases i using Fin.cases with
  | zero => simp [eq_comm (a := (0 : Fin 4))]
  | succ i =>
    simp only [Fin.succ_inj, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Fin.cons_succ]
    rw [D_fft hf, ← mul_assoc, ← mul_assoc, sg_self, one_mul]
    simp_rw [mul_assoc Complex.I]
    rw [fft_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem bend_pilot (hv : Rapid v) {X} (hx : |r X| < 1) :
    bend (pilot v) X = embed (fWall (gradient v) (y X)) := by
  ext i j
  rw [bend_entry]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [pilot_zero, D_const, embed]
  · rw [pilot_D hv hx]
    simp [pilot_zero, D_const, embed]
  · rw [pilot_D hv hx]
    simp [pilot_zero, D_const, embed]
  · rw [pilot_D hv hx, pilot_D hv hx]
    simp only [embed, of_apply, Fin.cons_succ, fWall_entry (rapid_gradient hv), gradient_entry]
    exact (fft_add (rapid_pv hv ..) (rapid_pv hv ..) _).symm

end

theorem probe_gradient [Dia.API] [Collar.Theory] [WAction.Theory] [GreenTheory] [SchAPI]
    {v : V 3 → CV 3} (hv : Rapid v) : Probe (gradient v) 0 := by
  have hp : Rapid (pilot v) := rapid_pi_iff.mpr (rapid_pilot hv)
  obtain ⟨H, hh⟩ := wrap (rapid_bend (rapid_pilot hv)) (symm_bend _)
  have e (Y : V 3) {u} (hu : |u| < 1) :
      bend (pilot v) (pt u Y) = embed (fWall (gradient v) Y) :=
    bend_pilot hv hu
  have bw := hh.wallOf_of (fun Y => e Y (by simp))
  have hf := hh.free (bend_free hp.smooth pilot_zero)
  have hw : Gentle H ∧ corner H = 0 := by
    refine hh.gentle_even fun Y => ?_
    filter_upwards [continuousAt_id.abs.eventually
      (gt_mem_nhds (by simp : |id (0 : ℝ)| < 1))] with u hu
    change |u| < 1 at hu
    rw [e Y hu, e Y (by rw [abs_neg]; exact hu)]
    exact ⟨rfl, fun i => rfl⟩
  exact probe_of_zero (rapid_gradient hv) hw.1 hh.deckEven hf bw hw.2

/-! ## Wall decomposition off the cone -/

section

variable {p : V 3} {a : CM 3}

theorem transverse_symm (ha : a.IsSymm) : (transverse p a).IsSymm := by
  have hs : (screen p)ᵀ = screen p := by
    simp only [screen, transpose_sub, ceta3_transpose, transpose_smul, transpose_vecMulVec]
  simp only [Matrix.IsSymm, transverse, transpose_sub, transpose_mul, transpose_smul,
    ceta3_transpose, hs, ha.eq, Matrix.mul_assoc]

theorem transverse_tt (hp : minkSq p ≠ 0) (ha : a.IsSymm) : TT p (transverse p a) := by
  have he : vec p ⬝ᵥ (ceta3 *ᵥ vec p) = (minkSq p : ℂ) := cmink_vec _ _
  have hi := Complex.ofReal_ne_zero.mpr hp
  have ht : screen p *ᵥ ceta3 *ᵥ vec p = 0 := by
    rw [screen, sub_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, he,
      smul_smul, inv_mul_cancel₀ hi, one_smul, mulVec_mulVec, ceta3_mul_self, one_mulVec,
      sub_self]
  have hu : screen p * ceta3 * screen p = screen p := by
    conv_lhs => rhs; rw [screen]
    rw [mul_sub, Matrix.mul_smul, mul_vecMulVec, ← mulVec_mulVec, ht, zero_vecMulVec,
      smul_zero, sub_zero, Matrix.mul_assoc, ceta3_mul_self, Matrix.mul_one]
  have hs : tr (screen p) = 2 := by
    rw [screen, tr_sub, tr_smul, tr, ceta3_mul_self, tr, mul_vecMulVec, trace_vecMulVec,
      dotProduct_comm, he, inv_mul_cancel₀ hi]
    norm_num
  have hz : tr (screen p * ceta3 * a * ceta3 * screen p) = dot (screen p) a := by
    rw [tr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle, trace_mul_cycle]
    simp only [dot, tr, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc ceta3, Matrix.mul_assoc ceta3, hu, Matrix.mul_assoc ceta3]
  refine ⟨transverse_symm ha, ?_, ?_⟩
  · rw [transverse, tr_sub, tr_smul, hz, hs]
    ring
  · rw [transverse, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ht, smul_zero, mulVec_zero,
      sub_self]

def tracePart (p : V 3) (a : CM 3) := dot (screen p) a / 2

def patch (p : V 3) (a : CM 3) : CM 3 :=
  (2 : ℂ)⁻¹ • ((ceta3 + screen p) * (ceta3 * a * ceta3) - tracePart p a • (1 : CM 3))

def lever (p : V 3) (a : CM 3) : CV 3 :=
  (minkSq p : ℂ)⁻¹ • (patch p a *ᵥ vec p)

theorem patch_eq (ha : a.IsSymm) :
    transverse p a + tracePart p a • ceta3 +
      ((ceta3 - screen p) * (patch p a)ᵀ + patch p a * (ceta3 - screen p)) = a := by
  have hs : (screen p)ᵀ = screen p := by
    simp only [screen, transpose_sub, ceta3_transpose, transpose_smul, transpose_vecMulVec]
  simp only [patch, transpose_smul, transpose_sub, transpose_mul, transpose_add,
    ceta3_transpose, hs, ha.eq, transpose_one, transverse, tracePart]
  have h : ceta3 * ceta3 * a * ceta3 * ceta3 = a := by
    rw [ceta3_mul_self, Matrix.one_mul, Matrix.mul_assoc, ceta3_mul_self, Matrix.mul_one]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, h]
  module

theorem patch_vec (ha : a.IsSymm) :
    transverse p a + tracePart p a • ceta3 +
      (vecMulVec (vec p) (lever p a) + vecMulVec (lever p a) (vec p)) = a := by
  have e : ceta3 - screen p = (minkSq p : ℂ)⁻¹ • vecMulVec (vec p) (vec p) := by
    rw [screen, sub_sub_cancel]
  have h := patch_eq (p := p) ha
  rw [e, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, vecMul_transpose, mul_vecMulVec] at h
  rw [lever, vecMulVec_smul, smul_vecMulVec]
  exact h

end

theorem smooth_bil {E F G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {B : F → G → H} (h : Bil B)
    {f : E → F} {g : E → G} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => B (f y) (g y)) x :=
  h.contDiff.contDiffAt.comp x (hf.prodMk hg)

theorem smooth_minkSq : ContDiff ℝ ∞ minkSq := bil_mink.diag.contDiff

section

variable {p : V 3}

theorem smooth_pole (hp : minkSq p ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => (minkSq p : ℂ)⁻¹) p :=
  ((Complex.ofRealCLM.contDiff.comp smooth_minkSq).contDiffAt).inv
    (Complex.ofReal_ne_zero.mpr hp)

theorem smooth_screen (hp : minkSq p ≠ 0) : ContDiffAt ℝ ∞ screen p :=
  contDiffAt_const.sub ((smooth_pole hp).smul
    (smooth_bil bil_outer lin_vec.contDiff.contDiffAt lin_vec.contDiff.contDiffAt))

variable {a : V 3 → CM 3}

theorem smooth_tracePart (hp : minkSq p ≠ 0) (ha : ContDiffAt ℝ ∞ a p) :
    ContDiffAt ℝ ∞ (fun p => tracePart p (a p)) p :=
  (smooth_bil bil_pair (smooth_screen hp) ha).div_const _

theorem smooth_patch (hp : minkSq p ≠ 0) (ha : ContDiffAt ℝ ∞ a p) :
    ContDiffAt ℝ ∞ (fun p => patch p (a p)) p :=
  (contDiffAt_const (c := (2 : ℂ)⁻¹)).smul
    ((smooth_bil bil_matmul (contDiffAt_const.add (smooth_screen hp))
      (smooth_bil bil_matmul (smooth_bil bil_matmul contDiffAt_const ha) contDiffAt_const)).sub
      ((smooth_tracePart hp ha).smul contDiffAt_const))

theorem smooth_transverse (hp : minkSq p ≠ 0) (ha : ContDiffAt ℝ ∞ a p) :
    ContDiffAt ℝ ∞ (fun p => transverse p (a p)) p :=
  (smooth_bil bil_matmul (smooth_bil bil_matmul (smooth_bil bil_matmul
      (smooth_bil bil_matmul (smooth_screen hp) contDiffAt_const) ha) contDiffAt_const)
    (smooth_screen hp)).sub ((smooth_tracePart hp ha).smul (smooth_screen hp))

/-- Amplitude after projection. -/
def projected (a : V 3 → CM 3) (p : V 3) := transverse p (a p)

theorem test_projected {s : Set (V 3)} (ha : Test s a) (hs : ∀ p ∈ s, minkSq p ≠ 0) :
    Test s (projected a) :=
  ha.of_tsupport (fun p hp => smooth_transverse (hs p (ha.sub hp)) ha.smooth.contDiffAt)
    (fun p hp => by rw [projected, ha.on_tsupport.out hp, transverse_zero])

end

def clear : Set (V 3) := {p | minkSq p ≠ 0}

variable {a : V 3 → CM 3}

theorem returns_projected [Dia.API] [Collar.Theory] [WAction.Theory] [GreenTheory] [SchAPI]
    (ha : Test clear a) (hs : ∀ p, (a p).IsSymm)
    (hp : Probe (projected a) (reply a)) : Returns a := by
  let v := fun p => lever p (a p)
  let b := fun p => tracePart p (a p)
  let t := fun p => b p • ceta3
  have hv : Test clear v :=
    ha.of_tsupport (fun p h =>
      (smooth_pole (ha.sub h)).smul (smooth_bil bil_mulVec
        (smooth_patch (ha.sub h) ha.smooth.contDiffAt) lin_vec.contDiff.contDiffAt))
      (fun p h => by simp [v, lever, patch, tracePart, ha.on_tsupport.out h])
  have ht : Test clear t :=
    ha.of_tsupport (fun p h =>
      (smooth_tracePart (ha.sub h) ha.smooth.contDiffAt).smul contDiffAt_const)
      (fun p h => by simp [t, b, tracePart, ha.on_tsupport.out h])
  have hp' := hp.add (probe_trace (test_rapid ht) (g := b) (fun _ => rfl))
    |>.add (probe_gradient (test_rapid hv))
  have e : projected a + t + gradient v = a := funext (fun p => patch_vec (hs p))
  rwa [e, add_zero, add_zero] at hp'

def space : Set (V 3) := {p | 0 < minkSq p}
def early : Set (V 3) := {p | minkSq p < 0 ∧ p 0 < 0}
def late : Set (V 3) := {p | minkSq p < 0 ∧ 0 < p 0}
def punct : Set (V 3) := {p | p ≠ 0}

theorem space_clear : space ⊆ clear := fun p h => (show 0 < minkSq p from h).ne'
theorem early_clear : early ⊆ clear := fun _ h => h.1.ne
theorem late_clear : late ⊆ clear := fun _ h => h.1.ne

theorem isOpen_space : IsOpen space := isOpen_lt continuous_const smooth_minkSq.continuous

theorem isOpen_early : IsOpen early :=
  (isOpen_lt smooth_minkSq.continuous continuous_const).inter
    (isOpen_lt (continuous_apply _) continuous_const)

theorem isOpen_late : IsOpen late :=
  (isOpen_lt smooth_minkSq.continuous continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply _))

theorem clear_union : clear = space ∪ (early ∪ late) := by
  refine Subset.antisymm ?_ (union_subset space_clear (union_subset early_clear late_clear))
  intro p hp
  rcases lt_or_gt_of_ne (show minkSq p ≠ 0 from hp) with h|h
  · rcases lt_trichotomy (p 0) 0 with h'|h'|h'
    · exact .inr (.inl ⟨h, h'⟩)
    · rw [minkSq, mink_def, h'] at h
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    · exact .inr (.inr ⟨h, h'⟩)
  · exact .inl h

def ReadsOn (s : Set (V 3)) :=
  ∀ ⦃a : V 3 → CM 3⦄, Test s a → (∀ p, (a p).IsSymm) → Returns a

variable [Dia.API] [GreenTheory] [SchAPI]

theorem ReadsOn.union {s t} (hs : ReadsOn s) (ht : ReadsOn t)
    (os : IsOpen s) (ot : IsOpen t) : ReadsOn (s ∪ t) := by
  -- split as in `Test.induction`
  intro a ha hsym
  obtain ⟨χ, hc, -, he⟩ := test_cutoff
    ((show IsCompact (tsupport a) from ha.compact).diff ot) os
    (fun _ hp => (ha.sub hp.1).resolve_right hp.2)
  let b p := χ p • a p
  have hb : Test (s ∩ tsupport a) b := hc.smul_inter ha.on_tsupport
  have hd := ha.on_tsupport.subtract (hb.mono inter_subset_right)
  have hj : Test t (a - b) := by
    refine hd.on_tsupport.mono fun p hp => ?_
    by_contra hn
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hp
    filter_upwards [he p ⟨hd.sub hp, hn⟩] with q hq
    simp [b, hq]
  have sym (p) : (b p).IsSymm := (hsym p).smul _
  have h := (hs (hb.mono inter_subset_left) sym).add (ht hj (fun p => (hsym p).sub (sym p)))
  rwa [add_sub_cancel] at h

theorem readsOn_clear (hs : ReadsOn space) (he : ReadsOn early) (hl : ReadsOn late) :
    ReadsOn clear := by
  rw [clear_union]
  exact hs.union (he.union hl isOpen_early isOpen_late) isOpen_space
    (isOpen_early.union isOpen_late)

end Lens

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
