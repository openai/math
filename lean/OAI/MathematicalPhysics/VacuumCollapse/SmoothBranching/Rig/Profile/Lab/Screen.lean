module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab.Osc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Screen frames and light front coordinates

For optical test direction `n`, the screen chart of spacetime modulo
`L n` has coordinates `(U, transverse pair)`. We also develop here
the corresponding parametrization of the positive-temporal-frequency
cone, off a null set: by `k = frequency tested on L` and the
transverse frequencies (`kappa`, `perp` below).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg _root_.Filter _root_.Set MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff Topology

sb_fix_matrix

open _root_.Matrix

/-! ## Spatial frames -/

variable {d m : ℕ}

lemma outer_act (u : V m) (v w : V d) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [vecMulVec_mulVec]
  exact funext fun i => mul_comm _ _

/-- Orthogonal matrix; columns represent the frame vectors. -/
def Ortho (O : Mat d d) : Prop := Oᵀ * O = 1

namespace Ortho

variable {O P : Mat d d}

lemma one : Ortho (1 : Mat d d) := by simp [Ortho]

lemma neg (h : Ortho O) : Ortho (-O) := by simpa [Ortho] using h

lemma left (h : Ortho O) : Oᵀ * O = 1 := h

lemma right (h : Ortho O) : O * Oᵀ = 1 := mul_eq_one_comm.mp h

lemma transpose (h : Ortho O) : Ortho Oᵀ := by simpa [Ortho] using h.right

lemma inv (h : Ortho O) (x) : Oᵀ *ᵥ O *ᵥ x = x := by
  rw [mulVec_mulVec, h.left, one_mulVec]

lemma inv' (h : Ortho O) (x) : O *ᵥ Oᵀ *ᵥ x = x := by
  rw [mulVec_mulVec, h.right, one_mulVec]

lemma dot (h : Ortho O) (x y) : (O *ᵥ x) ⬝ᵥ (O *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.inv]

lemma rad_act (h : Ortho O) (x) : rad (O *ᵥ x) = rad x := by
  simp only [rad, h.dot]

lemma mul (h : Ortho O) (g : Ortho P) : Ortho (O * P) := by
  rw [Ortho, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ O, h.left,
    Matrix.one_mul, g.left]

lemma abs_det (h : Ortho O) : |O.det| = 1 := by
  rw [← Real.sqrt_sq_eq_abs, sq]
  nth_rw 1 [← det_transpose O]
  rw [← det_mul, h.left, det_one, Real.sqrt_one]

end Ortho

def house (y : V d) : Mat d d := 1 - (2 / (y ⬝ᵥ y)) • vecMulVec y y

lemma house_act (y x : V d) :
    house y *ᵥ x = x - ((2 / (y ⬝ᵥ y)) * (y ⬝ᵥ x)) • y := by
  rw [house, sub_mulVec, one_mulVec, smul_mulVec, outer_act, mul_smul]

lemma dot_self_ne {y : V d} (hy : y ≠ 0) : y ⬝ᵥ y ≠ 0 := by
  rw [← rad_sq]; exact pow_ne_zero _ (rad_eq_zero.not.mpr hy)

lemma ortho_house {y : V d} (hy : y ≠ 0) : Ortho (house y) := by
  have hs : (house y)ᵀ = house y := by simp [house]
  rw [Ortho, hs]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, house_act, house_act, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_sub, ← add_smul, one_mulVec]
  have hn := dot_self_ne hy
  rw [show _ + _ = (0 : ℝ) from ?_, zero_smul, sub_zero]
  field_simp
  ring

lemma dot_sub_unit {x y : V d} (hx : rad x = 1) (hy : rad y = 1) :
    (x - y) ⬝ᵥ (x - y) = 2 * (1 - x ⬝ᵥ y) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, rad_eq_one.mp hx, rad_eq_one.mp hy,
    dotProduct_comm y x]
  ring

lemma house_sub {x y : V d} (hx : rad x = 1) (hy : rad y = 1) (hne : x ≠ y) :
    house (x - y) *ᵥ x = y := by
  have hn := dot_self_ne (sub_ne_zero.mpr hne)
  rw [house_act, sub_dotProduct _ _ x, rad_eq_one.mp hx, dotProduct_comm y x]
  rw [div_mul_eq_mul_div, ← dot_sub_unit hx hy, div_self hn, one_smul, sub_sub_cancel]

lemma cd_house {y : V d} (hy : y ≠ 0) : ContDiffAt ℝ ∞ house y := by
  unfold house
  have h : ContDiff ℝ ∞ (fun y : V d => vecMulVec y y) := by
    apply contDiff_matrix.2
    intro i j
    exact (contDiff_apply ..).mul (contDiff_apply ..)
  exact contDiffAt_const.sub ((contDiffAt_const.div
    (contDiffAt_id.dotProduct contDiffAt_id) (dot_self_ne hy)).fun_smul h.contDiffAt)

/-- First axis of the spatial frame: optical test direction. -/
def normal (O : Mat 3 3) : V 3 := O *ᵥ axis

variable {O : Mat 3 3}

lemma normal_one : normal 1 = axis := one_mulVec _

lemma continuous_normal : Continuous normal :=
  continuous_id.matrix_mulVec continuous_const

lemma Ortho.unit (h : Ortho O) : rad (normal O) = 1 := (h.rad_act _).trans axis_rad

lemma frame_section (n : V 3) :
    ∃ F, ContinuousAt F n ∧ ∀ᶠ m in 𝓝 n, rad m = 1 → Ortho (F m) ∧ normal (F m) = m := by
  obtain ⟨P, hp, hn⟩ : ∃ P, Ortho P ∧ normal P ≠ n := by
    rcases eq_or_ne (normal 1) n with rfl | h
    · refine ⟨-1, Ortho.one.neg, ?_⟩
      rw [normal, neg_mulVec, one_mulVec, normal_one,
        Ne, neg_eq_self, ← rad_eq_zero, axis_rad]
      exact one_ne_zero
    · exact ⟨_, Ortho.one, h⟩
  refine ⟨fun m => house (normal P - m) * P, ?_, ?_⟩
  · exact (((cd_house (sub_ne_zero.mpr hn)).continuousAt).comp
      (continuousAt_const.sub continuousAt_id)).mul continuousAt_const
  filter_upwards [eventually_ne_nhds hn.symm] with m hm h
  refine ⟨(ortho_house (sub_ne_zero.mpr hm.symm)).mul hp, ?_⟩
  rw [normal, ← mulVec_mulVec]
  exact house_sub hp.unit h hm.symm

lemma exists_frame {n : V 3} (hn : rad n = 1) : ∃ O, Ortho O ∧ normal O = n := by
  obtain ⟨_, _, h⟩ := frame_section n
  exact ⟨_, h.self_of_nhds hn⟩

lemma axial (O : Mat 3 3) (x) : (Oᵀ *ᵥ x) 0 = normal O ⬝ᵥ x := by
  rw [normal, ← vecMul_transpose O axis, ← dotProduct_mulVec, axis, single_dotProduct, one_mul]

/-! ## The ray-space coordinates -/

def project (O : Mat 3 3) : V 4 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun z := tx (U (normal O) z) (sp (Oᵀ *ᵥ sp z))
    map_add' x y := by rw [U, dotProduct_add, sp_add, mulVec_add, sp_add, tx_add]; rfl
    map_smul' c x := by rw [U, dotProduct_smul, sp_smul, mulVec_smul, sp_smul, ← tx_smul]; rfl
  }

lemma project_apply (O z) :
    project O z = tx (z 0 - normal O ⬝ᵥ sp z) (sp (Oᵀ *ᵥ sp z)) := by
  change tx (_ ⬝ᵥ z) _ = _
  nth_rw 1 [← tx_sp z]
  rw [Pulse.tx_dot, neg_dotProduct, one_mul, sub_eq_add_neg]

lemma project_front (O z) : (project O z) 0 = U (normal O) z := rfl

lemma project_sp (O z) : sp (project O z) = sp (Oᵀ *ᵥ sp z) := rfl

lemma Ortho.project_tx (h : Ortho O) (t a x) :
    project O (tx t (O *ᵥ tx a x)) = tx (t - a) x := by
  rw [project_apply, tx_zero, sp_tx, ← axial, h.inv, sp_tx, tx_zero]

lemma Ortho.project_L (h : Ortho O) : project O (L (normal O)) = 0 := by
  rw [L, normal, axis, ← tx_single_zero, h.project_tx, sub_self, tx_zero_zero]

lemma project_one (y : V 3) : project 1 (tx (y 0) (tx 0 (sp y))) = y := by
  simpa only [one_mulVec, sub_zero, tx_sp] using Ortho.one.project_tx (y 0) 0 (sp y)

lemma continuous_project : Continuous project := by
  rw [← contDiff_zero (𝕜 := ℝ), contDiff_clm_apply_iff]
  intro z
  simp only [project_apply, contDiff_zero]
  exact (continuous_const.sub (continuous_normal.dotProduct continuous_const)).tx
    (continuous_id.matrix_transpose.matrix_mulVec continuous_const).sp

lemma Ortho.rad_project (h : Ortho O) (z : V 4) :
    rad (project O z) = rad (sp z - z 0 • normal O) := by
  have e : Oᵀ *ᵥ (sp z - z 0 • normal O) =
      tx ((normal O ⬝ᵥ sp z) - z 0) (sp (Oᵀ *ᵥ sp z)) := by
    rw [mulVec_sub, mulVec_smul, normal, h.inv]
    nth_rw 1 [← tx_sp (Oᵀ *ᵥ sp z)]
    rw [axial, axis, ← tx_single_zero, ← tx_smul, mul_one, smul_zero, ← tx_sub, sub_zero,
      tx_single_zero]; rfl
  rw [← h.transpose.rad_act (sp z - z 0 • normal O), e, project_apply]
  simp only [rad, Pulse.tx_dot]
  congr 1
  ring

/-! ## Cone parametrization -/

def kappa (O : Mat 3 3) (ξ : V 3) : ℝ := rad ξ - normal O ⬝ᵥ ξ

def perp (O : Mat 3 3) (ξ : V 3) : V 2 := -sp (Oᵀ *ᵥ ξ)

/-- Residual longitudinal frequency. -/
def slow (k : ℝ) (y : V 2) : ℝ := rad y ^ 2 / (2 * k)

def mode (O : Mat 3 3) (k : ℝ) (y : V 2) : V 3 :=
  O *ᵥ tx (slow k y - k / 2) (-y)

lemma freq_dot_L (O ξ) : freq ξ ⬝ᵥ L (normal O) = kappa O ξ := by
  rw [freq, L, Pulse.tx_dot, mul_one, neg_dotProduct, dotProduct_comm, kappa, sub_eq_add_neg]

lemma continuous_kappa (O) : Continuous (kappa O) :=
  continuous_rad.sub (continuous_const.dotProduct continuous_id)

lemma cd_perp (O) : ContDiff ℝ ∞ (perp O) :=
  (contDiff_const.matrix_mulVec contDiff_id).sp.neg

variable {ξ : V 3} {k : ℝ}

lemma rad_pos_of_kappa (h : 0 < kappa O ξ) : 0 < rad ξ :=
  rad_pos_iff.mpr (by rintro rfl; simp [kappa] at h)

lemma slow_nonneg (hk : 0 < k) (y) : 0 ≤ slow k y := by
  unfold slow; positivity

namespace Ortho

lemma kappa_mem (h : Ortho O) (ξ) : kappa O ξ ∈ Icc 0 (2 * rad ξ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_dotProduct_le (normal O) ξ)
  rw [h.unit] at hl hu
  unfold kappa
  constructor <;> linarith

lemma perp_sq (h : Ortho O) (ξ) :
    rad (perp O ξ) ^ 2 = kappa O ξ * (rad ξ + normal O ⬝ᵥ ξ) := by
  have e : (Oᵀ *ᵥ ξ) ⬝ᵥ (Oᵀ *ᵥ ξ) = rad ξ ^ 2 := by rw [h.transpose.dot, rad_sq]
  rw [← tx_sp (Oᵀ *ᵥ ξ), Pulse.tx_dot, axial] at e
  rw [perp, rad_neg, rad_sq, kappa]
  linear_combination e

lemma mode_kappa (h : Ortho O) (hk : 0 < kappa O ξ) :
    mode O (kappa O ξ) (perp O ξ) = ξ := by
  have s : slow (kappa O ξ) (perp O ξ) - kappa O ξ / 2 = normal O ⬝ᵥ ξ := by
    rw [slow, h.perp_sq]
    field_simp
    unfold kappa
    ring
  rw [mode, s, perp, neg_neg, ← axial, tx_sp, h.inv']

lemma rad_mode (h : Ortho O) (hk : 0 < k) (y) :
    rad (mode O k y) = slow k y + k / 2 := by
  apply (sq_eq_sq₀ (rad_nonneg _) (add_nonneg (slow_nonneg hk _) (by positivity))).mp
  rw [mode, h.rad_act, rad_sq, Pulse.tx_dot, ← rad_sq, rad_neg, slow]
  field_simp
  ring

lemma kappa_mode (h : Ortho O) (hk : 0 < k) (y) :
    kappa O (mode O k y) = k := by
  rw [kappa, h.rad_mode hk, ← axial, mode, h.inv, tx_zero]
  ring

lemma perp_mode (h : Ortho O) (k y) : perp O (mode O k y) = y := by
  rw [perp, mode, h.inv, sp_tx, neg_neg]

lemma freq_mode (h : Ortho O) (hk : 0 < k) (y z) :
    freq (mode O k y) ⬝ᵥ z =
      tx (slow k y) y ⬝ᵥ project O z + k * ((z 0 + normal O ⬝ᵥ sp z) / 2) := by
  nth_rw 1 [← tx_sp z]
  rw [freq, h.rad_mode hk, Pulse.tx_dot, neg_dotProduct, mode, ← vecMul_transpose,
    ← dotProduct_mulVec]
  rw [project_apply, Pulse.tx_dot]
  nth_rw 1 [← tx_sp (Oᵀ *ᵥ sp z)]
  rw [Pulse.tx_dot, neg_dotProduct, axial]
  ring

end Ortho

lemma measurable_mode (O) :
    Measurable (fun p : ℝ × V 2 => mode O p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × V 2 => O *ᵥ tx p.1 (-p.2)) :=
    continuous_const.matrix_mulVec (continuous_fst.tx continuous_snd.neg)
  unfold mode
  exact hc.measurable.comp (f := fun p : ℝ × V 2 => (slow p.1 p.2 - p.1 / 2, p.2))
    (((((continuous_rad.comp continuous_snd).pow 2).measurable.div
    (measurable_const.mul measurable_fst)).sub (measurable_fst.div_const 2)).prodMk measurable_snd)

/-! ## Change of variables -/

-- Same volume convention as RigM.Spaces.WaveAPI

lemma mp_tx (n : ℕ) : MeasurePreserving (txCLE n) volume volume := by
  have e : ⇑(txCLE n) =
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm := by
    ext z i
    change Fin.cons (α := fun _ => ℝ) z.1 z.2 i = Fin.insertNth (α := fun _ => ℝ) 0 z.1 z.2 i
    simp
  rw [e]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _

lemma Ortho.kappa_pos_ae (h : Ortho O) : ∀ᵐ ξ, 0 < kappa O ξ := by
  let f : V 3 →ₗ[ℝ] V 2 := {
    toFun := perp O
    map_add' := by simp [perp, mulVec_add, sp_add, add_comm]
    map_smul' := by simp [perp, mulVec_smul, sp_smul]
  }
  have hn : LinearMap.ker f ≠ ⊤ := by
    intro he
    let y : V 2 := fun _ => 1
    have e : mode O 1 y ∈ LinearMap.ker f := by rw [he]; trivial
    change perp O _ = 0 at e
    rw [h.perp_mode] at e
    exact one_ne_zero (congrFun e 0)
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_submodule _ _ hn)
  intro ξ he
  change perp O ξ = 0
  have hk : kappa O ξ = 0 := (not_lt.mp he).antisymm (h.kappa_mem ξ).1
  rw [← rad_eq_zero, ← sq_eq_zero_iff, h.perp_sq, hk, zero_mul]

namespace Cone

def chart (O : Mat 3 3) (ξ : V 3) : V 3 := tx (kappa O ξ) (perp O ξ)

lemma bij (h : Ortho O) : BijOn (chart O) {ξ | 0 < kappa O ξ} {p | 0 < p 0} := by
  refine ⟨fun _ e => e, ?_, ?_⟩
  · intro ξ hξ y hy e
    have a : kappa O ξ = kappa O y := congrFun e 0
    have b : perp O ξ = perp O y := congrArg sp e
    exact (h.mode_kappa hξ).symm.trans (by rw [a, b, h.mode_kappa hy])
  · intro p hp
    change 0 < p 0 at hp
    refine ⟨mode O (p 0) (sp p), ?_, ?_⟩
    · rwa [mem_ofPred, h.kappa_mode hp]
    · rw [chart, h.kappa_mode hp, h.perp_mode, tx_sp]

def changeMatrix (O : Mat 3 3) (ξ : V 3) :=
  (vecMulVec axis (Oᵀ *ᵥ dir ξ) - (1 : Mat 3 3)) * Oᵀ

def jacobian (O : Mat 3 3) (ξ : V 3) :=
  (Matrix.toLin' (changeMatrix O ξ)).toContinuousLinearMap

lemma deriv (h : Ortho O) (hk : 0 < kappa O ξ) :
    HasFDerivAt (chart O) (jacobian O ξ) ξ := by
  let A := (Matrix.toLin' Oᵀ).toContinuousLinearMap
  have e : chart O = fun ξ => rad ξ • axis - A ξ := by
    funext ξ
    change _ = _ - Oᵀ *ᵥ ξ
    rw [axis, ← tx_single_zero, ← tx_smul, mul_one, smul_zero,
      ← tx_sp (Oᵀ *ᵥ ξ), ← tx_sub, axial, zero_sub]
    rfl
  have hn := rad_pos_iff.mp (rad_pos_of_kappa hk)
  rw [e]
  convert! ((differentiableAt_rad hn).hasFDerivAt.smul_const axis).sub A.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro v
  change (changeMatrix O ξ) *ᵥ v = fderiv ℝ rad ξ v • axis - Oᵀ *ᵥ v
  rw [changeMatrix, ← mulVec_mulVec, sub_mulVec, outer_act, h.transpose.dot, one_mulVec,
    fderiv_rad hn]

lemma det (h : Ortho O) (hk : 0 < kappa O ξ) :
    |(jacobian O ξ).det| = kappa O ξ / rad ξ := by
  have b (y : V 3) : (vecMulVec axis y - (1 : Mat 3 3)).det = y 0 - 1 := by
    simp [det_fin_three, vecMulVec_apply, axis]
  change |LinearMap.det (Matrix.toLin' (changeMatrix O ξ))| = _
  rw [LinearMap.det_toLin', changeMatrix, det_mul, abs_mul, h.transpose.abs_det,
    mul_one, b, axial, dir, dotProduct_smul, smul_eq_mul, ← abs_neg]
  have hr := rad_pos_of_kappa hk
  have e : -((rad ξ)⁻¹ * (normal O ⬝ᵥ ξ) - 1) = kappa O ξ / rad ξ := by
    unfold kappa
    field_simp
    ring
  rw [e, abs_of_pos (div_pos hk hr)]

end Cone

open Lab.Cone in
/-- Transfer of integrals from ordinary spectral variables to the
positive half-space chart. No contribution from the missing ray. -/
lemma Ortho.transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Ortho O) {f : V 3 → E} {g : ℝ × V 2 → E}
    (hg : ∀ k y, k ≤ 0 → g (k, y) = 0)
    (he : ∀ ξ, 0 < kappa O ξ → f ξ = (kappa O ξ / rad ξ) • g (kappa O ξ, perp O ξ)) :
    (Integrable f ↔ Integrable g) ∧ ∫ ξ, f ξ = ∫ p, g p := by
  let s := {ξ | 0 < kappa O ξ}
  let t := chart O '' s
  have ht : t = {p | 0 < p 0} := (bij h).image_eq
  let G (x : V 3) := g (x 0, sp x)
  have hz : ∀ x ∉ t, G x = 0 := by
    rw [ht]
    exact fun x hx => hg _ _ (not_lt.mp hx)
  have hm : MeasurableSet s :=
    (isOpen_lt continuous_const (continuous_kappa O)).measurableSet
  have hr : volume.restrict s = volume :=
    Measure.restrict_eq_self_of_ae_mem h.kappa_pos_ae
  let F ξ := |(jacobian O ξ).det| • G (chart O ξ)
  have hF : f =ᵐ[volume.restrict s] F := by
    filter_upwards [ae_restrict_mem hm] with ξ hk
    dsimp only [F]
    rw [det h hk]
    exact he ξ hk
  have hd := fun ξ (hk : ξ ∈ s) => (Cone.deriv h hk).hasFDerivWithinAt (s := s)
  have emb : MeasurableEmbedding (txCLE 2) :=
    (txCLE 2).toHomeomorph.measurableEmbedding
  constructor
  · calc
      _ ↔ Integrable f (volume.restrict s) := by rw [hr]
      _ ↔ IntegrableOn F s volume := integrable_congr hF
      _ ↔ IntegrableOn G t volume :=
        (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd (bij h).injOn G).symm
      _ ↔ Integrable G volume := integrableOn_iff_integrable_of_support_subset
        (fun x hx => by_contra fun hn => hx (hz x hn))
      _ ↔ _ := ((mp_tx 2).integrable_comp_emb (g := G) emb).symm
  · calc
      _ = ∫ ξ in s, f ξ := by rw [hr]
      _ = ∫ ξ in s, F ξ := integral_congr_ae hF
      _ = ∫ x in t, G x :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume hm hd (bij h).injOn G).symm
      _ = ∫ x, G x := setIntegral_eq_integral_of_forall_compl_eq_zero hz
      _ = _ := ((mp_tx 2).integral_comp emb G).symm

/-! ## Transverse traces

Two traces will be used: the trace of the second differential
and the squared shear. In each case the contraction in the longitudinal
directions disappears, leaving a transverse trace.
-/

def basisVec (O : Mat 3 3) (i : Fin 3) : V 4 := tx 0 (O *ᵥ Pi.single i 1)

def across (O : Mat 3 3) (i : Fin 2) : V 4 := basisVec O i.succ

def clockVec : V 4 := tx 1 0

lemma clock_add (O) : clockVec + basisVec O 0 = L (normal O) := by
  rw [clockVec, basisVec, ← tx_add, add_zero, zero_add]; rfl

lemma Ortho.project_across (h : Ortho O) (i) :
    project O (across O i) = Pi.single i.succ 1 := by
  rw [across, basisVec, ← tx_single_succ, h.project_tx, sub_zero]

namespace Ortho

lemma complete (h : Ortho O) :
    eta 4 = (∑ i, vecMulVec (basisVec O i) (basisVec O i)) - vecMulVec clockVec clockVec := by
  ext i j
  simp only [eta, Matrix.sub_apply, Matrix.sum_apply, vecMulVec_apply, basisVec, clockVec]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [diagonal_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  next i j =>
    have e := congrFun (congrFun h.right i) j
    simpa [mul_apply, one_apply] using e.symm

private lemma trace_weight (X : Mat 4 4) (x : V 4) :
    trace (X * vecMulVec x x) = bil X x x := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, bil]

lemma trace_eta (h : Ortho O) (B : Mat 4 4) :
    trace (eta 4 * B) =
      (bil B (basisVec O 0) (basisVec O 0) + ∑ i, bil B (across O i) (across O i)) -
      bil B clockVec clockVec := by
  rw [trace_mul_comm, h.complete, mul_sub, Finset.mul_sum, trace_sub, trace_sum]
  simp only [trace_weight]
  rw [Fin.sum_univ_succ]
  rfl

variable {B : Mat 4 4}

lemma transverse_trace (h : Ortho O) (hs : B.IsSymm)
    (hb : ∀ v, bil B v (L (normal O)) = 0) :
    trace (eta 4 * B) = ∑ i, bil B (across O i) (across O i) := by
  simp only [← clock_add, bil_add_right] at hb
  rw [h.trace_eta]
  linarith [hb clockVec, hb (basisVec O 0), bil_comm hs clockVec (basisVec O 0)]

lemma square_trace (h : Ortho O) (hs : B.IsSymm)
    (hb : B *ᵥ L (normal O) = 0) :
    trace ((eta 4 * B) * (eta 4 * B)) =
      ∑ i, ∑ j, bil B (across O i) (across O j) ^ 2 := by
  have e (X : Mat 4 4) (hx : X.IsSymm) := h.transverse_trace (B := B * (X * B))
    (by rw [Matrix.IsSymm, transpose_mul, transpose_mul, hs.eq, hx.eq, Matrix.mul_assoc])
    (by intro v; rw [bil, ← mulVec_mulVec, ← mulVec_mulVec, hb]; simp)
  rw [Matrix.mul_assoc, e _ (by simp [Matrix.IsSymm, eta])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← trace_weight, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [e _ (by simp [Matrix.IsSymm])]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bil, ← mulVec_mulVec, ← mulVec_mulVec, outer_act, mulVec_smul, dotProduct_smul,
    ← bil, ← bil, bil_comm hs (across O j), smul_eq_mul, sq]

end Ortho

/-- Transverse Laplacian on `(U, x)`-space. -/
def transverse (F : V 3 → ℝ) (y : V 3) :=
  ∑ i : Fin 2, pd i.succ (pd i.succ F) y

lemma bil_hessian {u : V 4 → ℝ} (hu : ContDiff ℝ 2 u) (z v w) :
    bil (hessian u z) v w = fderiv ℝ (fderiv ℝ u) z v w := by
  rw [← sum_smul_single_one v,
    bil_sum_left, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bil_smul_left, map_smul, _root_.smul_apply]
  rw [← sum_smul_single_one w]
  simp_rw [bil_sum_right, map_sum, bil_smul_right, bil_single, hessian, of_apply,
    pd_pd_eq hu.contDiffAt, map_smul]
  rfl

lemma second_comp_clm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} (hf : ContDiff ℝ 2 f)
    (A : E →L[ℝ] F) (z v w) :
    fderiv ℝ (fderiv ℝ (fun z => f (A z))) z v w =
      fderiv ℝ (fderiv ℝ f) (A z) (A v) (A w) := by
  have e := iteratedFDeriv_comp_clm (k := 2) (y := z) A hf.contDiffAt
  have e' := iteratedFDeriv_two_apply (𝕜 := ℝ) (fun z => f (A z)) z ![v, w]
  rw [e, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply] at e'
  exact e'.symm

lemma symm_hessian {u : V 4 → ℝ} (hu : ContDiff ℝ 2 u) (z) :
    (hessian u z).IsSymm :=
  Matrix.ext fun _ _ => pd_comm hu.contDiffAt _ _

lemma Ortho.trace_hessian (h : Ortho O) {F : V 3 → ℝ} (hf : ContDiff ℝ 2 F) (z) :
    trace (eta 4 * hessian (fun z => F (project O z)) z) = transverse F (project O z) := by
  have hc : ContDiff ℝ 2 (fun z => F (project O z)) := hf.comp (project O).contDiff
  refine (h.transverse_trace (symm_hessian hc z) ?_).trans ?_
  · intro v
    rw [bil_hessian hc, second_comp_clm hf, h.project_L, map_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [bil_hessian hc, second_comp_clm hf, h.project_across, pd_pd_eq hf.contDiffAt]

/-! ## Uniqueness in the Poisson characterization

Only `C²` regularity is assumed. Subtract any two solutions and
take finite differences; these vanish at infinity and are transversely
harmonic. A weak maximum principle suffices.
-/

lemma transverse_max {F : V 3 → ℝ} (hf : ContDiff ℝ 2 F)
    {x} (h : IsLocalMax F x) : transverse F x ≤ 0 := by
  apply Finset.sum_nonpos
  intro i _
  let v : V 3 := Pi.single i.succ 1
  let c (t : ℝ) := x + t • v
  have hc t : HasDerivAt c v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  let g t := pd i.succ F (c t)
  have d t : HasDerivAt (F ∘ c) (g t) t :=
    (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ (hc t)
  have z : c 0 = x := by simp [c]
  have d' : HasDerivAt g (pd i.succ (pd i.succ F) x) 0 := by
    rw [← z]
    exact ((hf.pd (m := 1) _ (by decide)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ (hc 0)
  have gz : g 0 = 0 := by dsimp only [g]; rw [z, pd, h.fderiv_eq_zero]; rfl
  by_contra! pos
  have tc : Tendsto c (𝓝 0) (𝓝 x) := z ▸ (hc 0).continuousAt
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (c t) ≤ F x ∧ 0 < slope g 0 t := by
    exact ((tc.eventually h).filter_mono nhdsWithin_le_nhds).and
      (((hasDerivAt_iff_tendsto_slope.mp d').mono_left (nhdsGT_le_nhdsNE _)).eventually (lt_mem_nhds pos))
  obtain ⟨t, ht, b⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp e
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope (F ∘ c) g ht
    (fun u _ => (d u).continuousAt.continuousWithinAt) (fun u _ => d u)
  have bn := (b (right_mem_Ioc.mpr ht)).1
  have bp := (b (Ioo_subset_Ioc_self hr)).2
  rw [slope_def_field, gz, sub_zero, sub_zero, hr', Function.comp_apply,
    Function.comp_apply, z, sub_zero] at bp
  exact bp.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bn) ht.le) hr.1.le)

variable {F G : V 3 → ℝ}

lemma transverse_sub (hf : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 G) (y) :
    transverse (fun x => F x - G x) y = transverse F y - transverse G y := by
  rw [transverse, transverse, transverse, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    pds_fun_sub (l := [i.succ, i.succ]) hf.contDiffAt hg.contDiffAt

lemma transverse_sq (a : ℝ) (y) :
    transverse (fun z => a * z 1 ^ 2) y = 2 * a := by
  have d (i : Fin 3) : pd i (fun z => a * z 1 ^ 2) =
      fun z => (if 1 = i then 2 * a else 0) * z 1 := by
    funext z
    rw [pd_const_mul]
    simp_rw [sq]
    rw [pd_fun_mul (differentiableAt_apply ..) (differentiableAt_apply ..), pd_proj]
    split <;> ring
  simp only [transverse, d, pd_const_mul, pd_proj]
  simp [Fin.sum_univ_two]

lemma weak_max (hf : ContDiff ℝ 2 F) (hl : ∀ x, transverse F x = 0)
    (hd : Tendsto F (cocompact _) (𝓝 0)) (x) : F x ≤ 0 := by
  by_contra! pos
  obtain ⟨s, hs, b⟩ := mem_cocompact.mp (hd (gt_mem_nhds (half_pos pos)))
  have r {y} (h : F x / 2 ≤ F y) : y ∈ s := by
    by_contra he
    exact h.not_gt (b he)
  have hx := r (half_le_self pos.le)
  have c : Continuous (fun y : V 3 => y 1 ^ 2) := by fun_prop
  have bnd := (hs.image c).bddAbove
  obtain ⟨m, hm⟩ := bnd
  obtain ⟨a, ha, e⟩ : ∃ a : ℝ, 0 < a ∧ a * m < F x / 2 := by
    have t : Tendsto (fun a => a * m) (𝓝[>] 0) (𝓝 0) := by
      have t₀ : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using t₀.mul_const m
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (t.eventually (gt_mem_nhds (half_pos pos)))).exists
  have hc : ContDiff ℝ 2 (fun y : V 3 => -a * y 1 ^ 2) := by fun_prop
  obtain ⟨y, hy, h⟩ := hs.exists_isMaxOn ⟨x, hx⟩ (hf.sub hc).continuous.continuousOn
  have p : F x / 2 < F y := by
    have g := h hx
    simp only [mem_ofPred_eq] at g
    have b : a * y 1 ^ 2 ≤ a * m := mul_le_mul_of_nonneg_left (hm ⟨y, hy, rfl⟩) ha.le
    linarith only [g, b, e, show 0 ≤ a * x 1 ^ 2 by positivity]
  have n := hf.continuous.continuousAt.eventually (le_mem_nhds p)
  have d := transverse_max (hf.sub hc) (h.isLocalMax (show s ∈ 𝓝 y from mem_of_superset n fun _ => r))
  rw [transverse_sub hf hc, hl, transverse_sq] at d
  linarith only [d, ha]

lemma decay_shift (hf : ContDiff ℝ 2 F)
    (hd : Tendsto (fderiv ℝ F) (cocompact _) (𝓝 0)) (v : V 3) :
    Tendsto (fun x => F (x + v) - F x) (cocompact _) (𝓝 0) := by
  have m (x : V 3) : ∃ y, ‖x‖ + -‖v‖ ≤ ‖y‖ ∧ F (x + v) - F x = fderiv ℝ F y v := by
    have d (t : ℝ) :
        HasDerivAt (fun t => F (x + t • v)) (fderiv ℝ F (x + t • v) v) t := by
      have q : HasDerivAt (fun t => x + t • v) v t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
      exact (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ q
    obtain ⟨t, ⟨tp, tu⟩, e⟩ := exists_hasDerivAt_eq_slope _ (fun t => fderiv ℝ F (x + t • v) v)
      zero_lt_one (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
    refine ⟨x + t • v, ?_, by simpa using e.symm⟩
    have a := norm_sub_le (x + t • v) (t • v)
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg tp.le] at a
    linarith [mul_le_of_le_one_left (norm_nonneg v) tu.le]
  choose y hy he using m
  have hn := tendsto_atTop_mono hy
    (tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop)
  rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact] at hn
  simp_rw [he]
  exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto 0).comp (hd.comp hn)

lemma transverse_shift (F : V 3 → ℝ) (v x) :
    transverse (fun x => F (x + v)) x = transverse F (x + v) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (G : V 3 → ℝ) : pd i.succ (fun x => G (x + v)) = fun x => pd i.succ G (x + v) := by
    funext y; rw [pd, fderiv_comp_add_right]; rfl
  rw [e, e]

lemma harmonic_constant (hf : ContDiff ℝ 2 F) (hl : ∀ x, transverse F x = 0)
    (hd : Tendsto (fderiv ℝ F) (cocompact _) (𝓝 0)) (x y) : F x = F y := by
  suffices ∀ x y, F y ≤ F x from le_antisymm (this y x) (this x y)
  intro x y
  let v := y - x
  have h : ContDiff ℝ 2 (fun x => F (x + v)) := hf.comp (contDiff_id.add contDiff_const)
  have l := weak_max (h.sub hf)
    (fun z => by rw [transverse_sub h hf, transverse_shift, hl, hl, sub_self])
    (decay_shift hf hd v) x
  simpa [v, sub_nonpos] using l

lemma poisson_unique (hf : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 G)
    (ho : F 0 = G 0)
    (df : Tendsto (fderiv ℝ F) (cocompact _) (𝓝 0))
    (dg : Tendsto (fderiv ℝ G) (cocompact _) (𝓝 0))
    (hl : ∀ x, transverse F x = transverse G x) : F = G := by
  have d : Tendsto (fderiv ℝ (fun x => F x - G x)) (cocompact _) (𝓝 0) := by
    have t := df.sub dg
    rw [sub_self] at t
    exact t.congr (fun x => (fderiv_fun_sub
      (hf.differentiable (by decide) x) (hg.differentiable (by decide) x)).symm)
  funext x
  have e := harmonic_constant (hf.sub hg) (fun x => by rw [transverse_sub hf hg, hl, sub_self]) d x 0
  rw [ho, sub_self, sub_eq_zero] at e
  exact e

/-! Return to spacetime. -/

variable {p : Profile} {n : V 3} {u v : V 4 → ℝ}

lemma linearPhase_unique (hu : LinearPhase p n u) (hv : LinearPhase p n v) : u = v := by
  let w := u - v
  have du := hu.cd.differentiable (by decide)
  have dv := hv.cd.differentiable (by decide)
  have dw : Differentiable ℝ w := du.sub dv
  have df z : fderiv ℝ w z = fderiv ℝ u z - fderiv ℝ v z := fderiv_sub (du z) (dv z)
  have inv (t : ℝ) : (fun z => w (z + t • L n)) = w := by
    funext z
    have d (s : ℝ) : HasDerivAt (fun s => w (z + s • L n)) 0 s := by
      have q : HasDerivAt (fun s => z + s • L n) (L n) s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (L n)).const_add z
      have h := (dw _).hasFDerivAt.comp_hasDerivAt _ q
      rw [df, _root_.sub_apply, hu.transport, hv.transport, sub_self] at h
      exact h
    simpa using is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  have zero z : fderiv ℝ w z = 0 := by
    have h := (hu.decay z).sub (hv.decay z)
    rw [sub_self] at h
    refine tendsto_nhds_unique tendsto_const_nhds (h.congr fun t => ?_)
    rw [← df, ← fderiv_comp_add_right, inv]
  funext z
  simpa [w, hu.origin, hv.origin, sub_eq_zero] using is_const_of_fderiv_eq_zero dw zero z 0

lemma rad_escape {d : ℕ} {I : Type*} {l : Filter I} {f : I → V d} :
    Tendsto f l (cocompact _) ↔ Tendsto (fun i => rad (f i)) l atTop := by
  refine ⟨fun h => tendsto_atTop_mono (fun i => norm_le_rad (f i))
    (tendsto_norm_cocompact_atTop.comp h), fun h => ?_⟩
  intro s hs
  obtain ⟨t, ht, hts⟩ := mem_cocompact.mp hs
  obtain ⟨M, hM⟩ := ht.bddAbove_image continuous_rad.continuousOn
  exact (h.eventually (eventually_gt_atTop M)).mono fun i hi =>
    hts (fun he => hi.not_ge (hM ⟨_, he, rfl⟩))

def seam (O : Mat 3 3) : V 3 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun y := tx 0 (O *ᵥ tx (-y 0) (sp y))
    map_add' y z := by
      rw [Pi.add_apply, sp_add, neg_add, tx_add, mulVec_add, ← tx_add, add_zero]
    map_smul' c y := by
      rw [Pi.smul_apply, sp_smul, smul_eq_mul, ← mul_neg, tx_smul, mulVec_smul,
        RingHom.id_apply, ← tx_smul, mul_zero]
  }

lemma Ortho.project_seam (h : Ortho O) (y) : project O (seam O y) = y := by
  change project O (tx 0 _) = _
  rw [h.project_tx, sub_neg_eq_add, zero_add, tx_sp]

lemma Ortho.seam_project (h : Ortho O) (z) :
    seam O (project O z) = z + (-z 0) • L (normal O) := by
  let w := seam O (project O z) - z
  have hw : project O w = 0 := by
    unfold w
    rw [map_sub, h.project_seam, sub_self]
  have e := h.rad_project w
  rw [hw, rad_zero] at e
  have es := sub_eq_zero.mp (rad_eq_zero.mp e.symm)
  have et : w 0 = -z 0 := zero_sub _
  rw [add_comm, ← sub_eq_iff_eq_add]
  change w = _
  rw [L, ← tx_smul, mul_one, ← et, ← es, tx_sp]

private lemma decay_pre {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {I : Type*} {l : Filter I} (z : I → X) (A : X →L[ℝ] Y)
    {f : Y → ℝ} (hf : ContDiff ℝ 2 f)
    (d : Tendsto (fun i => fderiv ℝ f (A (z i))) l (𝓝 0)) :
    Tendsto (fun i => fderiv ℝ (f ∘ A) (z i)) l (𝓝 0) := by
  simp_rw [fderiv_comp _ (hf.differentiable (by decide) _) A.differentiableAt, A.fderiv]
  exact ((((ContinuousLinearMap.compL ℝ X Y ℝ).flip A).continuous).tendsto 0).comp d

lemma Ortho.decay_iff (h : Ortho O)
    (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 F)
    (he : u = fun z => F (project O z)) :
    Tendsto (fun x => fderiv ℝ u (tx 0 x)) (cocompact _) (𝓝 0) ↔
      Tendsto (fderiv ℝ F) (cocompact _) (𝓝 0) := by
  constructor
  · intro d
    have ht : Tendsto (fun y => sp (seam O y)) (cocompact _) (cocompact _) := by
      apply rad_escape.mpr
      apply (rad_escape.mp tendsto_id).congr
      intro y
      have e := h.rad_project (seam O y)
      rw [h.project_seam, show seam O y 0 = 0 from rfl, zero_smul, sub_zero] at e
      exact e
    have dt : Tendsto (fun y => fderiv ℝ u (seam O y)) (cocompact _) (𝓝 0) := d.comp ht
    have fe : F = u ∘ seam O := by rw [he]; ext y; simp [h.project_seam]
    rw [fe]
    exact decay_pre id (seam O) hu dt
  · intro d
    rw [he]
    apply decay_pre (tx 0) (project O) hf
    have ht : Tendsto (fun x => project O (tx 0 x)) (cocompact _) (cocompact _) := by
      apply rad_escape.mpr
      simp only [h.rad_project, tx_zero, sp_tx, zero_smul, sub_zero]
      exact rad_escape.mp tendsto_id
    exact d.comp ht

lemma potential_unique (hn : rad n = 1) (hu : Potential p n u) (hv : Potential p n v) :
    u = v := by
  obtain ⟨O, h, rfl⟩ := exists_frame hn
  let F := u ∘ seam O
  let G := v ∘ seam O
  have hf : ContDiff ℝ 2 F := hu.cd.comp (seam O).contDiff
  have hg : ContDiff ℝ 2 G := hv.cd.comp (seam O).contDiff
  have eu : u = fun z => F (project O z) := by
    ext z; simp only [F, Function.comp_apply, h.seam_project, hu.invariant]
  have ev : v = fun z => G (project O z) := by
    ext z; simp only [G, Function.comp_apply, h.seam_project, hv.invariant]
  suffices F = G by rw [eu, ev, this]
  refine poisson_unique hf hg ?_ ((h.decay_iff hu.cd hf eu).mp hu.decay)
    ((h.decay_iff hv.cd hg ev).mp hv.decay) ?_
  · simp [F, G, hu.origin, hv.origin]
  obtain ⟨a, ha, ea⟩ := hu.poisson
  obtain ⟨b, hb, eb⟩ := hv.poisson
  intro y
  rw [← h.project_seam y, ← h.trace_hessian hf, ← h.trace_hessian hg,
    ← eu, ← ev, ← neg_inj, ea, eb, linearPhase_unique ha hb]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab
