module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KCanvas.WaveTraceTransit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan

/-!
# Lifting the standard cylinder profiles

Auxiliary bounds (including bounds on the bend, at the center and uniformly
up to two derivatives). Use compactness, smoothness and transfer to lift
the complete coordinate change to price space without explicit differentiation
of singular expressions at the center. The lifted formulas apply through a
collar and include bounds for the lifted bend. Also check the gauge Jacobian
at the center, radial coordinate change, and orthogonal symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
namespace PolarBound
open _root_.Set
open scoped Real _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology

sb_fix_matrix

variable {p : V 4}

/-! ### Radial coordinates and center Jacobian -/

lemma source (h : rad (sp p) ≤ 1.9) : p ∈ polarToDisk.source :=
  mem_polarToDisk.mpr (by linarith [Real.two_le_pi])

lemma radius (hp : p ∈ polarToDisk.source) :
    2 * Real.arctan (rad (sp (polarToDisk p))) = rad (sp p) := by
  have h := mem_polarToDisk.mp hp
  rw [rad_polarToDisk hp, Real.arctan_tan] <;> linarith [rad_nonneg (sp p)]

lemma direction (hp : p ∈ polarToDisk.source) :
    dir (sp (polarToDisk p)) = dir (sp p) := by
  rw [polarToDisk_formula, sp_tx]
  have h := mem_polarToDisk.mp hp
  have := Real.strictAntiOn_cos ⟨rad_nonneg (sp p), h.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ h
  rw [Real.cos_pi] at this
  exact dir_smul (mul_pos (inv_pos.mpr (by linarith)) (sinc_pos (rad_nonneg _) h)) _

lemma shift {s : V 4} (hs : sp s = 0) :
    (fun q => polarToDisk (q + s)) = fun q => polarToDisk q + s := by
  funext q
  rw [polarToDisk_formula, polarToDisk_formula, Pi.add_apply, sp_add, hs, add_zero]
  conv => rhs; rhs; rw [← tx_sp s, hs]
  rw [← tx_add, add_zero]

lemma jac_shift {s : V 4} (hs : sp s = 0) (p : V 4) :
    jacmat polarToDisk (p + s) = jacmat polarToDisk p := by
  ext
  rw [jacmat_apply, jacmat_apply, pd, pd, ← fderiv_comp_add_right, shift hs, fderiv_add_const]

lemma cd_jac {k : ℕ∞ω} (hp : p ∈ polarToDisk.source) :
    ContDiffAt ℝ k (jacmat polarToDisk) p :=
  (contDiffAt_polarToDisk hp).jacmat le_rfl

private lemma f_neg {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : V 4 → Y}
    (hf : DifferentiableAt ℝ f (-p)) :
    fderiv ℝ (fun p => f (-p)) p = -fderiv ℝ f (-p) := by
  change fderiv ℝ (f ∘ Neg.neg) p = _
  rw [(hf.hasFDerivAt.comp p (hasFDerivAt_id (𝕜 := ℝ) p).neg).fderiv]
  simp

lemma jac_neg (hp : p ∈ polarToDisk.source) :
    jacmat polarToDisk (-p) = jacmat polarToDisk p := by
  have hm : -p ∈ polarToDisk.source := by
    rwa [mem_polarToDisk, sp_neg, rad_neg, ← mem_polarToDisk]
  have : (fun p => polarToDisk (-p)) = fun p => -polarToDisk p := by
    funext q
    rw [polarToDisk_formula, polarToDisk_formula, Pi.neg_apply, sp_neg, rad_neg, smul_neg, tx_neg]
  have hd := f_neg ((contDiffAt_polarToDisk hm).differentiableAt (n := 1) one_ne_zero)
  rw [this, fderiv_fun_neg, neg_inj] at hd
  ext
  rw [jacmat_apply, jacmat_apply, pd, pd, hd]

lemma djac_center (hp : sp p = 0) : fderiv ℝ (jacmat polarToDisk) p = 0 := by
  rw [← zero_add p, ← fderiv_comp_add_right, funext (jac_shift hp)]
  have h : (0 : V 4) ∈ polarToDisk.source := source (by norm_num)
  have e := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
    ((polarToDisk.open_source.eventually_mem h).mono (fun _ => jac_neg))
  rw [f_neg, neg_zero] at e
  · have h2 := add_eq_zero_iff_eq_neg.mpr e.symm
    rw [← two_smul ℝ, smul_eq_zero] at h2
    exact h2.resolve_left two_ne_zero
  · rw [neg_zero]
    exact (cd_jac (k := 1) h).differentiableAt one_ne_zero

open S3 in
lemma jac_center (hp : sp p = 0) :
    jacmat polarToDisk p = Matrix.diagonal (tx 1 (fun _ => 1/2)) := by
  rw [← zero_add p, jac_shift hp]
  let a := fun p : V 4 => (1 + Real.cos (rad (sp p)))⁻¹ * Real.sinc (rad (sp p))
  have hr : ContDiffAt ℝ 1 (fun p : V 4 => rad (sp p) ^ 2) 0 := by
    simp only [rad_sq, dotProduct, sp]
    fun_prop
  have ha : ContDiffAt ℝ 1 a 0 := by
    have hc : ContDiffAt ℝ 1 (fun p : V 4 => Real.cos (rad (sp p))) 0 := by
      simp_rw [← cs_sq]
      exact (analytic_cs _).contDiffAt.comp _ hr
    exact ((contDiffAt_const.add hc).inv (by norm_num)).mul
      (cmAt_flat_iff.mp (cmAt_sinc (f := fun p => rad (sp p)) (cmAt_flat_iff.mpr hr)))
  have h := (contDiffAt_polarToDisk (source (p := 0) (by norm_num))).differentiableAt
    (n := 1) one_ne_zero
  ext i j
  rw [jacmat_apply, ← pd_apply h, Matrix.diagonal_apply]
  simp_rw [polarToDisk_formula]
  induction i using Fin.cases with
  | zero =>
    simp_rw [tx_zero]
    exact pd_proj _
  | succ i =>
    simp_rw [tx_succ]
    change pd j (a * (fun p => p i.succ)) 0 = _
    rw [pd_mul (ha.differentiableAt one_ne_zero) (differentiableAt_apply _ _), pd_proj]
    split <;> norm_num [a]

/-! ### Compact-slab estimates -/

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure Spatial (f : V 4 → Y) : Prop where
  shift : ∀ {s : V 4}, sp s = 0 → ∀ p, f (p + s) = f p
  cd : ∀ {p}, rad (sp p) ≤ 1.9 → ContDiffAt ℝ ∞ f p

variable {f : V 4 → Y}

lemma Spatial.iter_tx (h : Spatial f) (n : ℕ) (p : V 4) :
    iteratedFDeriv ℝ n f p = iteratedFDeriv ℝ n f (tx 0 (sp p)) := by
  let s := tx 0 (sp p) - p
  have hs : sp s = 0 := by simp [s, sp_sub]
  rw [show tx 0 (sp p) = p + s by simp [s], ← iteratedFDeriv_comp_add_right,
    funext (h.shift hs)]

lemma le_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma Spatial.bound (h : Spatial f) (n : ℕ) :
    ∃ C, ∀ p, rad (sp p) ≤ 1.9 → ‖iteratedFDeriv ℝ n f p‖ ≤ C := by
  have hc : ContinuousOn (iteratedFDeriv ℝ n f ∘ tx 0) {x | rad x ≤ 1.9} := fun _ hx =>
    ((h.cd (by simpa using hx)).continuousAt_iteratedFDeriv (le_inf n)).comp_continuousWithinAt
      (continuousWithinAt_const.tx continuousWithinAt_id)
  obtain ⟨C, hC⟩ := (isCompact_rad_le _).exists_bound_of_continuousOn hc
  exact ⟨C, fun p hp => by rw [h.iter_tx]; exact hC _ hp⟩

lemma displacement : Spatial (fun p => polarToDisk p - p) where
  shift hs p := by rw [congrFun (shift hs) p, add_sub_add_right_eq_sub]
  cd hp := (contDiffAt_polarToDisk (source hp)).sub contDiffAt_id

lemma jac : Spatial (jacmat polarToDisk) where
  shift := jac_shift
  cd hp := cd_jac (source hp)

lemma det_inv : Spatial (fun p => (jacmat polarToDisk p).det⁻¹) where
  shift hs p := by rw [jac_shift hs]
  cd hp := (jac.cd hp).matrix_det.inv (det_polarToDisk_ne (source hp))

lemma factor : Spatial (Canvas.factor 1) where
  shift hs p := by simp only [Canvas.factor, sp_add, hs, add_zero]
  cd {p} _ := by
    unfold Canvas.factor
    simp_rw [one_mul, ← S3.cs_sq, rad_sq, dotProduct, sp]
    exact (S3.analytic_cs _).contDiffAt.comp _ (by fun_prop)

variable [Canvas.EmptyAPI]

lemma empty : Spatial Canvas.emptyMetric where
  shift hs p := Canvas.emptyMetric_eq_of_sp (by rw [sp_add, hs, add_zero])
  cd _ := Canvas.EmptyAPI.smooth.contDiffAt

def bend (p : V 4) : Mat 4 4 := Canvas.emptyMetric p - eta 4

lemma cd_bend : ContDiff ℝ ∞ bend := Canvas.EmptyAPI.smooth.sub contDiff_const

lemma bend_spatial : Spatial bend where
  shift hs p := by rw [bend, empty.shift hs, bend]
  cd _ := cd_bend.contDiffAt

lemma bend_time (p : V 4) {n : ℕ} (v : Fin n → Fin 4) (hv : 0 ∈ range v) :
    iteratedFDeriv ℝ n bend p (fun i => Pi.single (v i) 1) = 0 := by
  have : (bend ∘ tx 0) ∘ spCLM 3 = bend := by
    funext q
    simp only [Function.comp_apply, bend, spCLM_apply]
    rw [Canvas.emptyMetric_eq_of_sp (sp_tx ..)]
  have hd : ContDiff ℝ ∞ (bend ∘ tx 0) := cd_bend.comp (contDiff_const.tx contDiff_id)
  rw [← this, (spCLM 3).iteratedFDeriv_comp_right hd _ (le_inf n),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  obtain ⟨i, hi⟩ := hv
  exact ContinuousMultilinearMap.map_coord_zero _ i (by rw [spCLM_apply, hi, sp_single_zero])

open Metric in
lemma bend_bound : ∃ C : ℕ, ∀ p, rad (sp p) ≤ 1.9 → ∀ n, n ≤ 2 →
    ‖iteratedFDeriv ℝ n bend p‖ ≤ C * rad (sp p) ^ (2 - n) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V 4) 1.9).exists_bound_of_continuousOn
    (cd_bend.continuous_iteratedFDeriv (le_inf 2)).continuousOn
  obtain ⟨C, hC⟩ := exists_nat_ge B
  refine ⟨C, fun p hp n hn => ?_⟩
  have h2 : ∀ q ∈ closedBall 0 (rad (sp p)), ‖iteratedFDeriv ℝ 2 bend q‖ ≤ C :=
    fun _ hq => (hB _ (closedBall_subset_closedBall hp hq)).trans hC
  have hc : (0 : V 4) ∈ closedBall 0 (rad (sp p)) := mem_closedBall_self (rad_nonneg _)
  have ht : tx 0 (sp p) ∈ closedBall 0 (rad (sp p)) := by
    rw [mem_closedBall_zero_iff, norm_tx, max_le_iff, norm_zero]
    exact ⟨rad_nonneg _, norm_le_rad _⟩
  have h1 : ∀ q ∈ closedBall 0 (rad (sp p)), ‖fderiv ℝ bend q‖ ≤ C * rad (sp p) := by
    intro q hq
    have hd : ContDiff ℝ ∞ (fderiv ℝ bend) := cd_bend.fderiv_right (by simp)
    have M := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le (C := (C : ℝ))
      (fun _ _ => hd.differentiable (by simp) _) (fun x hx => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact h2 x hx) hc hq
    have he : fderiv ℝ bend 0 = 0 := by
      unfold bend
      rw [fderiv_sub_const, Canvas.EmptyAPI.deriv_center rfl]
    rw [he, sub_zero, sub_zero] at M
    exact M.trans (by gcongr; exact mem_closedBall_zero_iff.mp hq)
  rw [bend_spatial.iter_tx]
  interval_cases n
  · rw [norm_iteratedFDeriv_zero, Nat.sub_zero, sq, ← mul_assoc]
    have M := (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => cd_bend.differentiable (by simp) _) h1 hc ht
    rw [show bend 0 = 0 by rw [bend, Canvas.emptyMetric_zero, sub_self], sub_zero, sub_zero] at M
    have := rad_nonneg (sp p)
    exact M.trans (by gcongr; exact mem_closedBall_zero_iff.mp ht)
  · simpa [norm_iteratedFDeriv_one] using h1 _ ht
  · simpa using h2 _ ht

end PolarBound
end

namespace KCanvas.Geometry
open ZoomCalc AxK Ultra
open scoped _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

/-! ### Compactness to transfer -/

section

variable [Zoom] {p : KV 4} {x : Hy (V 4)}

lemma read_rad (hx : Reads p x) : Reads (srad p) (rad (sp x)) := by
  rw [srad_eq]
  exact hx.space.krad

lemma raw_in (hp : p ∈ band 0) (hx : Reads p x) : Ev (rad (sp x) ≤ 1.9) := by
  have h := (read_rad hx).ev_lt (.real 1.9)
  exact (h ((rad_le hp).trans_lt (by norm_num [map_ofNat]))).mono fun e => e.le

lemma near (hp : p ∈ band 0) : NearZ p (band 0) := ⟨0, disc_band hp⟩

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : V 4 → Y}

lemma spatial_rate (h : PolarBound.Spatial g) : RateZ g (band 0) 0 0 := by
  intro p hp x hx n
  obtain ⟨C, hc⟩ := h.bound n
  have hh := raw_in hp hx
  refine ⟨hh.mono (fun he => (h.cd he).of_le (PolarBound.le_inf n)), ?_⟩
  simp only [mul_zero, sub_zero, stepR_zero]
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (hh.mono (hc _))) (.const C)

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B Y] [RepsCart B Y] {f : KV 4 → B}

lemma spatial_regular [TransferTheory] (h : PolarBound.Spatial g) (m : ModelsOn f g (band 0)) :
    RegularZ 0 f (band 0) where
  lifts := by rw [thick_band]; exact ⟨_, m⟩
  hol _ hp := TransferTheory.hol_of_rate (fun _ h => m (disc_band hp h))
    ((spatial_rate h).mono (disc_band hp))

lemma spatial_price (h : PolarBound.Spatial g) (m : ModelsOn f g (band 0)) (hp : p ∈ band 0) :
    Price 0 (f p) :=
  (m hp (.rep p)).price_norm_iff.mpr ((spatial_rate h).value hp (.rep p))

end

/-! ### Lifting the coordinate change -/

lemma model_factor : ModelsOn factor (Canvas.factor 1) (band 0) := by
  intro p _ x hx
  simp only [factor, Canvas.factor, one_mul]
  exact (read_rad hx).cos

lemma draw_factor (hp : p ∈ band 0) : DrawsAt factor (Canvas.factor 1) p :=
  model_factor.drawsAt (spatial_rate PolarBound.factor).tame (near hp)

variable [TransferTheory]

lemma model_displacement : ModelsOn (fun p => toDisk p - p) (fun x => polarToDisk x - x)
    (band 0) := by
  have sh := (spatial_rate PolarBound.displacement).tame.models_shadowZ (B := KV 4)
  intro p hp x hx
  -- Read the value at a single specially chosen representative.
  have hy : Reads p (vecT (rep (p 0)) (rep (space p))) := by
    simpa only [vecT_space] using (Reads.rep (p 0)).vecT (.rep (space p))
  have he : Reads (KESU.exp p) (ESU.exp (vecT (rep (p 0)) (rep (space p)))) := by
    simp only [ESU.exp, vecT_zero, space_vecT]
    exact (Reads.rep (p 0)).pair (KSph.reads_of _)
  have he' := he.kesu_stereo (by linarith [denom_pos hp])
  have hd := (sh hp hy).uniq (he'.sub hy)
  have := sh hp hx
  rw [hd] at this
  exact this

lemma draw_toDisk (hp : p ∈ band 0) : DrawsAt toDisk polarToDisk p := by
  have h := model_displacement.drawsAt (spatial_rate PolarBound.displacement).tame (near hp)
  simpa only [sub_add_cancel] using h.add .id

lemma model_toDisk : ModelsOn toDisk polarToDisk (band 0) :=
  modelsOn_of_drawsAt (fun _ => draw_toDisk)

lemma regular_toDisk : RegularZ 0 toDisk (band 0) where
  lifts := by rw [thick_band]; exact ⟨_, model_toDisk⟩
  hol p hp := by
    have h := spatial_regular PolarBound.displacement model_displacement
    simpa only [sub_add_cancel] using (h.hol p hp).add .id

lemma maps_disc [ArcTheory] {w : ℝ} (hw : 0 ≤ w) (hp : p ∈ band 0) :
    Set.MapsTo toDisk (disc w p) (disc w (toDisk p)) := by
  intro q hq
  have hq' := disc_anti hw hq
  obtain ⟨v, hv, h⟩ := hq
  have d := ArcTheory.price_sub_disc
    ((spatial_regular PolarBound.displacement model_displacement).hol p hp)
    (fun _ e => by
      exact (spatial_price PolarBound.displacement model_displacement (disc_band hp e) :))
    hq' mem_kBall h
  rw [zero_add, sub_zero, sub_sub_sub_comm] at d
  exact ⟨_, hv, (by simpa only [sub_add_cancel] using d.add h)⟩

omit [TransferTheory] in
lemma read_source (hp : p ∈ band 0) (hx : Reads p x) :
    Ev (x ∈ polarToDisk.source) :=
  (raw_in hp hx).mono fun h => PolarBound.source h

omit [TransferTheory] in
lemma read_single (i : Fin 4) : Reads (Pi.single i 1 : KV 4) (Pi.single i 1) := by
  intro j
  simp only [Pi.single_apply]
  by_cases h : j = i
  · simp only [ite_eq_left h]; exact .one
  · simp only [ite_eq_right h]; exact .zero

/-! ### Lifting the metric -/

lemma model_jac : ModelsOn (Cal.Jac toDisk) (jacmat polarToDisk) (band 0) := by
  intro p hp x hx i j
  have h := (((draw_toDisk hp).apply i).difZ (read_single j)).reads hx
  apply h.congr
  refine (read_source hp hx).mono fun e => ?_
  change _ = jacmat polarToDisk x i j
  rw [jacmat_apply, ← pd_apply ((contDiffAt_polarToDisk e).differentiableAt (n := 1) one_ne_zero)]
  rfl

lemma draw_jac (hp : p ∈ band 0) : DrawsAt (Cal.Jac toDisk) (jacmat polarToDisk) p :=
  model_jac.drawsAt (spatial_rate PolarBound.jac).tame (near hp)

lemma unit_jac (hp : p ∈ band 0) : ExactPrice 0 (Cal.Jac toDisk p).det := by
  have h : PolarBound.Spatial (fun x => (jacmat polarToDisk x).det) :=
    ⟨fun hs _ => by rw [PolarBound.jac_shift hs], fun h => (PolarBound.jac.cd h).matrix_det⟩
  have m := modelsOn_of_drawsAt (fun _ hp => (draw_jac hp).det)
  refine ⟨(spatial_price h m hp :), fun hh => ?_⟩
  have hi := spatial_rate PolarBound.det_inv
  have he := ((m hp (.rep p)).mul (hi.tame.models_shadowZ (B := K) hp (.rep p))).eq .one
    ((read_source hp (.rep p)).mono fun e => mul_inv_cancel₀ (det_polarToDisk_ne e))
  have g := hh.mul_price (hi.price_shadowZ (B := K) hp)
  rw [add_zero, he] at g
  exact ExactPrice.one.low g

open ZoomCalc.ZRead.Builtin

omit [TransferTheory] in
lemma read_bg (hx : Reads p x) : Reads (kBg p) (bg x) :=
  diagonal (fun _ => iteConst _ (fun _ => .neg .one) (fun _ => hx.space.factor.pow _))

lemma model_empty : ModelsOn emptyMetric Canvas.emptyMetric (band 0) := by
  intro p hp x hx
  have j := model_jac hp hx
  exact (((transpose j).mul (read_bg (model_toDisk hp hx))).mul j).congr
    ((read_source hp hx).mono fun e => pullback_polarToDisk e)

section
omit [TransferTheory]

lemma read_eta : Reads (keta 4) (eta 4) :=
  diagonal (fun _ => iteConst _ (fun _ => .neg .one) (fun _ => .one))

lemma rad_zero : srad p = 0 ↔ ksp p = 0 := by
  rw [srad_eq, ← sq_eq_zero_iff, krad_sq, dotProduct_self_eq_zero]

lemma band_center (hp : srad p = 0) : p ∈ band 0 :=
  .inl (hp.trans_le (half_pos K.pi_pos).le)

lemma read_center (hp : srad p = 0) : Reads p (tx (rep (p 0)) 0) := by
  conv => lhs; rw [← ktx_ksp p, rad_zero.mp hp]
  exact (Reads.rep _).ktx .zero

lemma read_diag : Reads (Matrix.diagonal (vec4 (1:K) (1/2) (1/2) (1/2)))
    (Matrix.diagonal (tx 1 (fun _ => 1/2))) := by
  refine diagonal (fun i => ?_)
  have h : Reads (1/2 : K) (1/2) := .div .one (.ofNat 2) two_ne_zero
  fin_cases i
  · exact Reads.one (A := K)
  all_goals exact h

end

lemma center (hp : srad p = 0) : emptyMetric p = keta 4 :=
  (model_empty (band_center hp) (read_center hp)).eq read_eta
    (.of_forall (Canvas.emptyMetric_center (sp_tx ..)))

lemma jac_center (hp : srad p = 0) :
    Cal.Jac toDisk p = Matrix.diagonal (vec4 1 (1/2) (1/2) (1/2)) :=
  (model_jac (band_center hp) (read_center hp)).eq read_diag
    (.of_forall (PolarBound.jac_center (sp_tx ..)))

lemma d_jac_center (hp : srad p = 0) (a : Fin 4) :
    Cal.D a (Cal.Jac toDisk) p = 0 := by
  apply (((draw_jac (band_center hp)).difZ (read_single a)).reads (read_center hp)).eq .zero
  refine .of_forall ?_
  intro _
  rw [PolarBound.djac_center (sp_tx ..)]
  rfl

section
omit [TransferTheory]

lemma read_dir (hx : Reads p x) (hp : srad p ≠ 0) :
    Reads (sdir p) (dir (sp x)) :=
  ((read_rad hx).inv hp).smul hx.space

lemma dt_eq : dt = ktx 1 0 := by funext i; fin_cases i <;> rfl

lemma read_square (hx : Reads p x) : Reads (KerrK.square p) (Matrix.vecMulVec x x) :=
  fun i j => (hx i).mul (hx j)

lemma read_screen (hx : Reads p x) (hp : srad p ≠ 0) :
    Reads (1 - KerrK.square dt - KerrK.square (dr p)) (Canvas.emptyScreen x) := by
  rw [dt_eq]
  exact .sub (.sub .one (read_square (.ktx .one .zero))) (read_square (.ktx .zero (read_dir hx hp)))

lemma read_sinc (hx : Reads p x) (hp : srad p ≠ 0) :
    Reads (K.sin (srad p) / srad p) (Real.sinc (rad (sp x))) :=
  let h := read_rad hx
  (h.sin.div h hp).congr
    ((h.abs.ev_pos (abs_pos.mpr hp)).mono fun e => (Real.sinc_of_ne_zero (abs_pos.mp e)).symm)

end

lemma formula (hp : p ∈ band 0) (hr : srad p ≠ 0) :
    emptyMetric p = keta 4 + ((K.sin (srad p) / srad p)^2 - 1) •
      (1 - KerrK.square dt - KerrK.square (dr p)) :=
  let hx := Reads.rep p
  (model_empty hp hx).uniq
    (read_eta.add ((((read_sinc hx hr).pow 2).sub .one).smul (read_screen hx hr)))

/-! ### Bend estimates -/

lemma model_bend : ModelsOn bend PolarBound.bend (band 0) :=
  fun _ hp _ hx => (model_empty hp hx).sub read_eta

section
variable [Canvas.EmptyAPI]

lemma draw_empty (hp : p ∈ band 0) : DrawsAt emptyMetric Canvas.emptyMetric p :=
  model_empty.drawsAt (spatial_rate PolarBound.empty).tame (near hp)

lemma read_bend (hp : p ∈ band 0) (hx : Reads p x) {n : ℕ} (v : Fin n → Fin 4) :
    Reads (iterZ n bend p (fun i => Pi.single (v i) 1))
      (iteratedFDeriv ℝ n PolarBound.bend x (fun i => Pi.single (v i) 1)) :=
  model_bend.reads_iterZ (spatial_rate PolarBound.bend_spatial).tame (near hp) hx
    (fun i => read_single (v i))

lemma bend_time (hp : p ∈ band 0) {n : ℕ} (v : Fin n → Fin 4) (hv : 0 ∈ Set.range v) :
    iterZ n bend p (fun i => Pi.single (v i) 1) = 0 :=
  (read_bend hp (.rep p) v).eq .zero (.of_forall (PolarBound.bend_time _ _ hv))

lemma bend_bound : ∃ C : ℕ, ∀ p ∈ band 0, ∀ n, n ≤ 2 → ∀ (v : Fin n → Fin 4), ∀ i j,
    |iterZ n bend p (fun k => Pi.single (v k) 1) i j| ≤ C * srad p ^ (2 - n) := by
  obtain ⟨C, h⟩ := PolarBound.bend_bound
  refine ⟨C, fun p hp n hn v i j => ?_⟩
  have hx := Reads.rep p
  apply (read_bend hp hx v i j).abs.le ((Reads.natCast C).mul ((read_rad hx).pow _))
  refine (raw_in hp hx).mono fun e => le_trans ?_ (h _ e _ hn)
  rw [← Real.norm_eq_abs]
  refine (Matrix.norm_entry_le_entrywise_sup_norm _).trans ?_
  exact (ContinuousMultilinearMap.le_opNorm ..).trans (by simp [Pi.norm_single])

end

/-! ### Rotation invariance -/

open _root_.Matrix KESU

variable {O : KMat 3 3}

section
omit [TransferTheory]

lemma block_ktx (O : KMat 3 3) (t : K) (x : KV 3) :
    spatialBlock O *ᵥ ktx t x = ktx t (O *ᵥ x) := by
  funext i
  unfold mulVec dotProduct
  rw [Fin.sum_univ_succ]
  induction i using Fin.cases <;>
    simp [spatialBlock, vecT_zero, vecT_succ, ktx_zero, ktx_succ]

lemma block_transpose (O : KMat 3 3) : (spatialBlock O)ᵀ = spatialBlock Oᵀ := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [spatialBlock, vecT_zero, vecT_succ]

lemma block_ortho (h : Oᵀ * O = 1) : (spatialBlock O)ᵀ * spatialBlock O = 1 := by
  apply ext_of_mulVec_single
  intro i
  rw [← ktx_ksp (Pi.single i 1), ← mulVec_mulVec, block_ktx,
    block_transpose, block_ktx, mulVec_mulVec, h, one_mulVec, one_mulVec]

lemma eta_eq : keta 4 = 1 - KerrK.square dt - KerrK.square dt := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [keta, diagonal_apply, one_apply, KerrK.square, dt_eq, ktx_zero, ktx_succ,
      vecMulVec_apply, Ne.symm (Fin.succ_ne_zero _)]

lemma square_pull (B : KMat 4 4) (v : KV 4) :
    Bᵀ * KerrK.square v * B = KerrK.square (Bᵀ *ᵥ v) := by
  rw [KerrK.square, KerrK.square, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose]

end

lemma invariant (hp : p ∈ band 0) (h : Oᵀ * O = 1) (t : K) :
    (spatialBlock O)ᵀ * emptyMetric (ktx t (O *ᵥ ksp p)) * spatialBlock O =
      emptyMetric p := by
  let q := ktx t (O *ᵥ ksp p)
  change _ * emptyMetric q * _ = _
  have hs : ksp q = _ := ksp_ktx ..
  have hr : srad q = srad p := by
    rw [srad, srad, hs, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  have hq : q ∈ band 0 := by simpa only [band, Set.mem_ofPred_eq, hr] using hp
  have hd : (spatialBlock O)ᵀ *ᵥ dt = dt := by
    rw [dt_eq, block_transpose, block_ktx, mulVec_zero]
  have hn : (spatialBlock O)ᵀ *ᵥ dr q = dr p := by
    rw [dr, block_transpose, block_ktx, hr, hs, mulVec_smul, mulVec_mulVec, h, one_mulVec, dr]
  by_cases hz : srad p = 0
  · rw [center hz, center (hr.trans hz)]
    simp only [eta_eq, Matrix.mul_sub, Matrix.sub_mul, square_pull, Matrix.mul_one,
      hd, block_ortho h]
  · rw [formula hp hz, formula hq (hr ▸ hz), hr]
    simp only [eta_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, square_pull, Matrix.mul_one, hd, hn, block_ortho h]

/-! ### Radius and assembly -/

lemma radius (hp : p ∈ band 0) :
    2 * K.arctan (srad (toDisk p)) = srad p :=
  let hx := Reads.rep p
  ((Reads.ofNat 2).mul (Reads.arctan (read_rad (model_toDisk hp hx)))).eq (read_rad hx)
    ((read_source hp hx).mono fun e => PolarBound.radius e)

lemma direction (hp : p ∈ band 0) : sdir (toDisk p) = sdir p := by
  by_cases hr : srad p = 0
  · have : toDisk p = p :=
      (model_toDisk hp (read_center hr)).eq (read_center hr)
        (.of_forall (polarToDisk_center (sp_tx ..)))
    rw [this]
  have hd : srad (toDisk p) ≠ 0 := by
    intro e
    apply hr
    have h : K.arctan 0 = 0 :=
      (Reads.arctan Reads.zero).eq .zero (.of_forall Real.arctan_zero)
    rw [← radius hp, e, h, mul_zero]
  have hx := Reads.rep p
  exact (read_dir (model_toDisk hp hx) hd).eq (read_dir hx hr)
    ((read_source hp hx).mono fun e => PolarBound.direction e)

end

theorem provide [TransferTheory] [Canvas.EmptyAPI] [ArcTheory] : Transit where
  regular_toDisk := regular_toDisk
  regular_jac := spatial_regular PolarBound.jac model_jac
  regular_factor := spatial_regular PolarBound.factor model_factor
  regular_empty := spatial_regular PolarBound.empty model_empty
  maps_disc := maps_disc
  price_jac := spatial_price PolarBound.jac model_jac
  unit_jac := unit_jac
  radius := radius
  direction := direction
  jac_center := jac_center
  d_jac_center := d_jac_center
  center := center
  formula := formula
  invariant := invariant
  bend_time := bend_time
  bend_bound := bend_bound

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KCanvas.Geometry.provide

end KCanvas.Geometry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
