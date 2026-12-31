module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Foundation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Geometry and estimates for the blow-up charts

* Spatial dilations.
* Relations between actual and blown-up radial variables.
* Domains, bounds and normalization to a canonical section of the redundant annulus.
* Pointwise tame estimates in the annular variables.
* Basic `LogChart` calculus (composition, algebra, localization, derivative).
* Canonical evaluation constructors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Ultra.Grow

section
namespace Stab.Laser.Polar
open SmoothBranching.Extensions

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

variable {z : V 4} {s p a b d : ℝ}

/-! ## Spatial dilation -/

lemma rz_nonneg (z : V 4) : 0 ≤ rz z := rad_nonneg _

lemma rz_pos_iff : 0 < rz z ↔ sp z ≠ 0 := rad_pos_iff

@[simp] lemma sh_time (s : ℝ) (z : V 4) : sh s z 0 = z 0 := rfl

@[simp] lemma sp_sh (s : ℝ) (z : V 4) : sp (sh s z) = s • sp z := sp_tx ..

@[simp] lemma sh_tx (s t : ℝ) (x : V 3) : sh s (tx t x) = tx t (s • x) := by simp [sh]

@[simp] lemma rz_tx (t : ℝ) (x : V 3) : rz (tx t x) = rad x := by simp [rz]

lemma rz_sh_abs (s : ℝ) (z : V 4) : rz (sh s z) = |s| * rz z := by
  simp only [rz, sp_sh, rad_smul]

lemma rz_sh (hs : 0 ≤ s) (z : V 4) : rz (sh s z) = s * rz z := by
  rw [rz_sh_abs, abs_of_nonneg hs]

@[simp] lemma sh_one (z : V 4) : sh 1 z = z := by simp [sh]

lemma sh_sh (s p : ℝ) (z : V 4) : sh s (sh p z) = sh (s*p) z := by
  simp [sh, smul_smul]

lemma sh_inv_sh (hs : s ≠ 0) (z : V 4) : sh s⁻¹ (sh s z) = z := by
  rw [sh_sh, inv_mul_cancel₀ hs, sh_one]

lemma sh_sh_inv (hs : s ≠ 0) (z : V 4) : sh s (sh s⁻¹ z) = z := by
  rw [sh_sh, mul_inv_cancel₀ hs, sh_one]

lemma sh_add (s : ℝ) (z w : V 4) : sh s (z + w) = sh s z + sh s w := by
  simp only [sh, Pi.add_apply, sp_add, smul_add, tx_add]

lemma sh_smul (s c : ℝ) (z : V 4) : sh s (c • z) = c • sh s z := by
  rw [sh, sp_smul, smul_comm, Pi.smul_apply, smul_eq_mul, tx_smul, sh]

def shCLM (s : ℝ) : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap { toFun := sh s, map_add' := sh_add s, map_smul' := sh_smul s }

lemma shCLM_apply (s : ℝ) (z : V 4) : shCLM s z = sh s z := rfl

lemma sh_single_time (s c : ℝ) : sh s (Pi.single 0 c) = Pi.single 0 c := by
  simp only [← tx_single_zero, sh_tx, smul_zero]

lemma sh_single_space (s c : ℝ) (i : Fin 3) :
    sh s (Pi.single i.succ c) = s • Pi.single i.succ c := by
  rw [← tx_single_succ, sh_tx, ← tx_smul, mul_zero]

lemma continuous_rz : Continuous rz := continuous_rad.comp continuous_sp

variable {n : ℕ∞ω}

lemma contDiffAt_rz (hz : 0 < rz z) : ContDiffAt ℝ n rz z :=
  (contDiffAt_rad (rz_pos_iff.mp hz)).comp z contDiff_sp.contDiffAt

lemma contDiff_rz_sq : ContDiff ℝ n (fun z => rz z ^ 2) :=
  contDiff_sq_rad.comp contDiff_sp

lemma contDiff_sh : ContDiff ℝ n (fun x : ℝ × V 4 => sh x.1 x.2) :=
  ((contDiff_apply ℝ ℝ _).comp contDiff_snd).tx (contDiff_fst.smul contDiff_snd.sp)

lemma continuous_sh : Continuous (fun x : ℝ × V 4 => sh x.1 x.2) :=
  (contDiff_sh (n := 0)).continuous

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}

lemma fderiv_comp_sh (hf : DifferentiableAt ℝ f (sh s z)) (v : V 4) :
    fderiv ℝ (fun y => f (sh s y)) z v = fderiv ℝ f (sh s z) (sh s v) := by
  change fderiv ℝ (fun y => f (shCLM s y)) z v = _
  rw [fderiv_fun_comp z (show DifferentiableAt ℝ f (shCLM s z) from hf)
    (shCLM s).differentiableAt, (shCLM s).fderiv]
  rfl

lemma pd_time_comp_sh (hf : DifferentiableAt ℝ f (sh s z)) :
    pd 0 (fun y => f (sh s y)) z = pd 0 f (sh s z) := by
  rw [pd, fderiv_comp_sh hf, sh_single_time, pd]

lemma pd_space_comp_sh (hf : DifferentiableAt ℝ f (sh s z)) (i : Fin 3) :
    pd i.succ (fun y => f (sh s y)) z = s • pd i.succ f (sh s z) := by
  rw [pd, fderiv_comp_sh hf, sh_single_space, map_smul, pd]

lemma smooth_of_comp_sh (hs : s ≠ 0) (hf : ContDiffAt ℝ n (fun y => f (sh s y)) z) :
    ContDiffAt ℝ n f (sh s z) := by
  have hc : ContDiffAt ℝ n (sh s⁻¹) (sh s z) := (shCLM s⁻¹).contDiff.contDiffAt
  have h : ContDiffAt ℝ n (fun y => f (sh s y)) (sh s⁻¹ (sh s z)) := by
    rwa [sh_inv_sh hs]
  simpa only [Function.comp_def, sh_sh_inv hs] using h.comp _ hc

end

/-! ## Open regions and elementary consequences -/

lemma isOpen_diamond (d : ℝ) : IsOpen {z | diamond d z} :=
  isOpen_lt ((continuous_apply 0).abs.add (continuous_const.mul continuous_rz)) continuous_const

lemma isOpen_punct (d : ℝ) : IsOpen {z | punct d z} :=
  (isOpen_diamond d).inter (isOpen_lt continuous_const continuous_rz)

lemma isOpen_slab (d : ℝ) : IsOpen {z | slab d z} :=
  isOpen_lt (continuous_apply 0).abs continuous_const

lemma diamond.eventually (h : diamond d z) : ∀ᶠ y in 𝓝 z, diamond d y :=
  (isOpen_diamond d).mem_nhds h

lemma punct.eventually (h : punct d z) : ∀ᶠ y in 𝓝 z, punct d y :=
  (isOpen_punct d).mem_nhds h

lemma slab.eventually (h : slab d z) : ∀ᶠ y in 𝓝 z, slab d y :=
  (isOpen_slab d).mem_nhds h

lemma isOpen_ann : IsOpen {x : ℝ × V 4 | ann x.1 x.2} :=
  isOpen_Ioo.preimage ((continuous_rz.comp continuous_snd).max continuous_fst)

lemma ann.eventually (h : ann p z) : ∀ᶠ y : ℝ × V 4 in 𝓝 (p, z), ann y.1 y.2 :=
  isOpen_ann.mem_nhds h

lemma ann.eventually_right (h : ann p z) : ∀ᶠ y in 𝓝 z, ann p y :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.eventually

lemma ann.eventually_left (h : ann p z) : ∀ᶠ p' in 𝓝 p, ann p' z :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.eventually

lemma diamond.mono {d' : ℝ} (h : diamond d z) (hd : d ≤ d') : diamond d' z :=
  lt_of_lt_of_le h hd

lemma slab.mono {d' : ℝ} (h : slab d z) (hd : d ≤ d') : slab d' z :=
  lt_of_lt_of_le h hd

lemma punct.mono {d' : ℝ} (h : punct d z) (hd : d ≤ d') : punct d' z :=
  ⟨h.1.mono hd, h.2⟩

lemma slab_sh : slab d (sh s z) ↔ slab d z := Iff.rfl

lemma slab.pos (h : slab d z) : 0 < d := lt_of_le_of_lt (abs_nonneg _) h

lemma diamond.slab (h : diamond d z) : slab d z :=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (by norm_num) (rz_nonneg _))) h

lemma diamond.pos (h : diamond d z) : 0 < d := h.slab.pos

lemma diamond.rz (h : diamond d z) : rz z < d / 2 := by
  unfold diamond at h
  linarith only [h, abs_nonneg (z 0)]

lemma norm_le_max_rz (z : V 4) : ‖z‖ ≤ max |z 0| (rz z) := by
  have h := norm_tx (z 0) (sp z)
  simp only [tx_sp] at h
  exact h.le.trans (max_le_max le_rfl (norm_le_rad _))

lemma diamond.norm (h : diamond d z) : ‖z‖ < d :=
  (norm_le_max_rz z).trans_lt (max_lt h.slab (h.rz.trans (half_lt_self h.pos)))

lemma diamond_sh_zero : diamond d (sh 0 z) ↔ slab d z := by
  simp only [diamond, sh_time, rz_sh_abs, abs_zero, zero_mul, mul_zero, add_zero, slab]

lemma slab.eventually_diamond (h : slab d z) : ∀ᶠ s in 𝓝 (0 : ℝ), diamond d (sh s z) :=
  ((continuous_sh.tendsto _).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    (diamond_sh_zero.mpr h).eventually

lemma diamond_sh_mono {t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : diamond d (sh t z)) :
    diamond d (sh s z) := by
  simp only [diamond, sh_time, rz_sh hs, rz_sh (hs.trans hst)] at *
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hst (rz_nonneg _)) zero_le_two)) ht

lemma ann.rz_lt (h : ann p z) : rz z < 2 := (le_max_left ..).trans_lt h.2
lemma ann.lt (h : ann p z) : p < 2 := (le_max_right ..).trans_lt h.2

lemma ann_zero_iff : ann 0 z ↔ 1/2 < rz z ∧ rz z < 2 := by
  rw [ann, max_eq_left (rz_nonneg z)]

lemma ann.of_zero (h : ann 0 z) (hp : p < 2) : ann p z :=
  ⟨lt_max_of_lt_left (ann_zero_iff.mp h).1, max_lt h.rz_lt hp⟩

lemma ann.to_zero (h : ann p z) (hp : p ≤ 1/2) : ann 0 z :=
  ann_zero_iff.mpr ⟨(lt_max_iff.mp h.1).resolve_right hp.not_gt, h.rz_lt⟩

lemma ann.rz_pos (h : ann 0 z) : 0 < rz z :=
  lt_trans (by norm_num) (ann_zero_iff.mp h).1

lemma ann.norm (h : ann p z) (hz : slab d z) : ‖z‖ ≤ max d 2 :=
  (norm_le_max_rz z).trans (max_le_max (le_of_lt hz) h.rz_lt.le)

/-! ## Wavelength -/

lemma bOK.mono {a' : ℝ} (h : bOK a b) (ha : a ≤ a') : bOK a' b :=
  ⟨h.1, h.2.trans (min_le_min ha le_rfl)⟩

lemma bOK.neg (h : bOK a b) : bOK a (-b) :=
  ⟨neg_ne_zero.mpr h.1, by rw [abs_neg]; exact h.2⟩

lemma bOK.abs_le (h : bOK a b) : |b| ≤ 1 := h.2.trans (min_le_right ..)

lemma pow_four_pos (hb : b ≠ 0) : 0 < b^4 := by positivity

lemma bOK.pow_le (h : bOK a b) : b^4 ≤ 1 :=
  (le_abs_self _).trans <| by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h.abs_le

lemma eventually_bOK (ha : 0 < a) : ∀ᶠ b in 𝓝[≠] (0 : ℝ), bOK a b :=
  Eventually.and self_mem_nhdsWithin <| eventually_nhdsWithin_of_eventually_nhds
    (continuous_abs.continuousAt.eventually (ge_mem_nhds (by simpa using lt_min ha one_pos)))

/-! ## Radial identities -/

lemma kap_nonneg (p : ℝ) (z : V 4) : 0 ≤ kap p z := Real.sqrt_nonneg _

lemma kap_sq (p : ℝ) (z : V 4) : kap p z ^ 2 = rz z ^ 2 + p ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

lemma rz_le_kap (p : ℝ) (z : V 4) : rz z ≤ kap p z :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma le_kap (p : ℝ) (z : V 4) : p ≤ kap p z :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

lemma ann.kap_lower (h : ann p z) : 1/2 < kap p z :=
  h.1.trans_le (max_le (rz_le_kap ..) (le_kap ..))

lemma ann.kap_pos (h : ann p z) : 0 < kap p z :=
  lt_trans (by norm_num) h.kap_lower

lemma kap_upper (hp : 0 ≤ p) (z : V 4) : kap p z ≤ rz z + p := by
  refine le_of_sq_le_sq ?_ (add_nonneg (rz_nonneg z) hp)
  rw [kap_sq, add_sq]
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (rz_nonneg _)) hp))
    le_rfl

lemma ann_of_kap_one (hp : 0 ≤ p) (h : kap p z = 1) : ann p z := by
  refine ⟨?_, (max_le (rz_le_kap ..) (le_kap ..)).trans_lt (by rw [h]; norm_num)⟩
  by_contra! he
  have ha := pow_le_pow_left₀ (rz_nonneg z) ((le_max_left ..).trans he) 2
  have hb := pow_le_pow_left₀ hp ((le_max_right ..).trans he) 2
  have hc := kap_sq p z
  rw [h] at hc
  linarith only [ha, hb, hc]

@[simp] lemma kap_zero (z : V 4) : kap 0 z = rz z := by
  simp [kap, Real.sqrt_sq (rz_nonneg z)]

lemma kap_sh (hs : 0 ≤ s) (p : ℝ) (z : V 4) : kap (s*p) (sh s z) = s * kap p z := by
  rw [kap, rz_sh hs, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  rfl

lemma kap_div (hs : 0 < s) (p : ℝ) (z : V 4) :
    kap (p/s) (sh s⁻¹ z) = kap p z / s := by
  rw [div_eq_inv_mul, kap_sh (inv_nonneg.mpr hs.le), div_eq_inv_mul]

lemma ann_normalize (hp : 0 ≤ p) (hk : 0 < kap p z) :
    ann (p / kap p z) (sh (kap p z)⁻¹ z) := by
  apply ann_of_kap_one (div_nonneg hp hk.le)
  rw [kap_div hk, div_self hk.ne']

lemma kap_far (hp : 0 < p) (z : V 4) : kap 1 (sh p⁻¹ z) = kap p z / p := by
  simpa only [div_self hp.ne'] using kap_div hp p z

lemma kap_one_pos (z : V 4) : 0 < kap 1 z := one_pos.trans_le (le_kap ..)

lemma continuous_kap : Continuous (fun x : ℝ × V 4 => kap x.1 x.2) :=
  (((continuous_rz.comp continuous_snd).pow 2).add (continuous_fst.pow 2)).sqrt

lemma contDiffAt_kap (h : 0 < kap p z) :
    ContDiffAt ℝ n (fun x : ℝ × V 4 => kap x.1 x.2) (p, z) :=
  (((contDiff_rz_sq.comp contDiff_snd).add (contDiff_fst.pow 2)).contDiffAt.sqrt <|
    (Real.sqrt_pos.mp h).ne')

@[simp] lemma rho_zero (z : V 4) : rho 0 z = rz z := by simp [rho]

lemma rz_le_rho (b : ℝ) (z : V 4) : rz z ≤ rho b z := rz_le_kap ..
lemma le_rho (b : ℝ) (z : V 4) : b^4 ≤ rho b z := le_kap ..

lemma rho_pos (hb : b ≠ 0) (z : V 4) : 0 < rho b z := (pow_four_pos hb).trans_le (le_rho ..)

lemma rho_upper (b : ℝ) (z : V 4) : rho b z ≤ rz z + b^4 :=
  kap_upper (by positivity) z

lemma frac_pos (hb : b ≠ 0) (z : V 4) : 0 < frac b z :=
  div_pos (pow_four_pos hb) (rho_pos hb z)

lemma frac_le_one (hb : b ≠ 0) (z : V 4) : frac b z ≤ 1 :=
  (div_le_one (rho_pos hb z)).mpr (le_rho ..)

lemma rho_mul_frac (hb : b ≠ 0) (z : V 4) : rho b z * frac b z = b^4 :=
  mul_div_cancel₀ _ (rho_pos hb z).ne'

lemma ann_base (hb : b ≠ 0) (z : V 4) : ann (frac b z) (base b z) :=
  ann_normalize (pow_four_pos hb).le (rho_pos hb z)

lemma sh_base (hb : b ≠ 0) (z : V 4) : sh (rho b z) (base b z) = z :=
  sh_sh_inv (rho_pos hb z).ne' z

lemma rho_sh (hs : 0 ≤ s) (h : s*p = b^4) (z : V 4) :
    rho b (sh s z) = s * kap p z := by
  rw [rho, ← h, kap_sh hs]

lemma frac_sh (hs : 0 < s) (h : s*p = b^4) (z : V 4) :
    frac b (sh s z) = p / kap p z := by
  rw [frac, rho_sh hs.le h, ← h, mul_div_mul_left _ _ hs.ne']

lemma base_sh (hs : 0 < s) (h : s*p = b^4) (z : V 4) :
    base b (sh s z) = sh (kap p z)⁻¹ z := by
  rw [base, sh_sh, rho_sh hs.le h, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

lemma rho_inner (b : ℝ) (z : V 4) : rho b (sh (b^4) z) = b^4 * kap 1 z :=
  rho_sh (by positivity) (mul_one _) z

lemma frac_inner (hb : b ≠ 0) (z : V 4) : frac b (sh (b^4) z) = (kap 1 z)⁻¹ := by
  rw [frac_sh (pow_four_pos hb) (mul_one _), one_div]

@[simp] lemma rho_neg (b : ℝ) (z : V 4) : rho (-b) z = rho b z := by
  simp [rho, (by decide : Even 4).neg_pow]

@[simp] lemma frac_neg (b : ℝ) (z : V 4) : frac (-b) z = frac b z := by
  simp [frac, (by decide : Even 4).neg_pow]

@[simp] lemma base_neg (b : ℝ) (z : V 4) : base (-b) z = base b z := by
  simp [base]

lemma continuous_rho : Continuous (fun x : ℝ × V 4 => rho x.1 x.2) :=
  continuous_kap.comp ((continuous_fst.pow _).prodMk continuous_snd)

lemma contDiffAt_rho (h : 0 < rho b z) :
    ContDiffAt ℝ n (fun x : ℝ × V 4 => rho x.1 x.2) (b, z) :=
  (contDiffAt_kap h).comp (f := fun x => (x.1^4, x.2)) (b, z)
    ((contDiff_fst.pow _).prodMk contDiff_snd).contDiffAt

/-! ## Chart domains

We record boundedness, stability when reducing the nonnegative variables, the
normalized section and invariance under normalization.
-/

lemma mem_axisDom : (s, z) ∈ axisDom d ↔
    0 ≤ s ∧ ann 0 z ∧ diamond d (sh s z) := Iff.rfl

lemma mem_farDom : (p, z) ∈ farDom d ↔
    0 ≤ p ∧ ann p z ∧ slab d z := Iff.rfl

lemma mem_bDom : (s, p, z, b) ∈ bDom a d ↔
    0 ≤ s ∧ 0 ≤ p ∧ ann p z ∧ diamond d (sh s z) ∧
    s*p ≤ 1 ∧ |b| ≤ min a 1 := Iff.rfl

lemma axisDom_mono {d' : ℝ} (hd : d ≤ d') : axisDom d ⊆ axisDom d' :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.mono hd⟩

lemma farDom_mono {d' : ℝ} (hd : d ≤ d') : farDom d ⊆ farDom d' :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.mono hd⟩

lemma bDom_mono {a' d' : ℝ} (ha : a ≤ a') (hd : d ≤ d') : bDom a d ⊆ bDom a' d' :=
  fun _ ⟨hs, hp, hn, hz, hsp, hb⟩ =>
    ⟨hs, hp, hn, hz.mono hd, hsp, hb.trans (min_le_min ha le_rfl)⟩

lemma axisDom_eventually (h : (s, z) ∈ axisDom d) :
    ∀ᶠ y in 𝓝 z, (s, y) ∈ axisDom d := by
  obtain ⟨hs, hn, hd⟩ := mem_axisDom.mp h
  filter_upwards [hn.eventually_right,
    ((continuous_sh.tendsto _).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
      hd.eventually] with y h₁ h₂ using ⟨hs, h₁, h₂⟩

lemma farDom_eventually (h : (p, z) ∈ farDom d) :
    ∀ᶠ y in 𝓝 z, (p, y) ∈ farDom d := by
  obtain ⟨hp, hn, hd⟩ := mem_farDom.mp h
  filter_upwards [hn.eventually_right, hd.eventually] with y u v using ⟨hp, u, v⟩

lemma bDom_eventually (h : (s, p, z, b) ∈ bDom a d) :
    ∀ᶠ y in 𝓝 z, (s, p, y, b) ∈ bDom a d := by
  obtain ⟨hs, hp, hn, hd, hsp, hb⟩ := mem_bDom.mp h
  filter_upwards [hn.eventually_right,
    ((continuous_sh.tendsto _).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
      hd.eventually] with y h₁ h₂ using ⟨hs, hp, h₁, h₂, hsp, hb⟩

lemma punct_of_axis (h : (s, z) ∈ axisDom d) (hs : 0 < s) : punct d (sh s z) :=
  ⟨h.2.2, by rw [rz_sh hs.le]; exact mul_pos hs h.2.1.rz_pos⟩

lemma far_of_bDom (h : (s, p, z, b) ∈ bDom a d) : (p, z) ∈ farDom d :=
  ⟨h.2.1, h.2.2.1, slab_sh.mp h.2.2.2.1.slab⟩

lemma axis_of_bDom (h : (s, p, z, b) ∈ bDom a d) (hp : p ≤ 1/2) : (s, z) ∈ axisDom d :=
  ⟨h.1, h.2.2.1.to_zero hp, h.2.2.2.1⟩

lemma bOK_of_bDom (h : (s, p, z, b) ∈ bDom a d)
    (hs : 0 < s) (hp : 0 < p) (he : s*p = b^4) : bOK a b := by
  refine ⟨fun hb => ?_, h.2.2.2.2.2⟩
  exact (mul_pos hs hp).ne' (he.trans (by simp [hb]))

lemma axisDom_s_lt (h : (s, z) ∈ axisDom d) : s < d := by
  obtain ⟨hs, hn, hd⟩ := mem_axisDom.mp h
  have hz := hd.rz
  rw [rz_sh hs] at hz
  linarith only [hz, mul_le_mul_of_nonneg_left (ann_zero_iff.mp hn).1.le hs]

lemma axisDom_norm {x : ℝ × V 4} (h : x ∈ axisDom d) : ‖x‖ ≤ max d 2 := by
  obtain ⟨hs, hn, hd⟩ := mem_axisDom.mp h
  rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hs]
  exact max_le ((axisDom_s_lt h).le.trans (le_max_left ..)) (hn.norm (slab_sh.mp hd.slab))

lemma farDom_norm {x : ℝ × V 4} (h : x ∈ farDom d) : ‖x‖ ≤ max d 2 := by
  obtain ⟨hp, hn, hd⟩ := mem_farDom.mp h
  rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hp]
  exact max_le (hn.lt.le.trans (le_max_right ..)) (hn.norm hd)

lemma bDom_s_le (h : (s, p, z, b) ∈ bDom a d) : s ≤ max d 2 := by
  rcases le_total p (1/2) with hp | hp
  · exact (axisDom_s_lt (axis_of_bDom h hp)).le.trans (le_max_left ..)
  · obtain ⟨hs, _, _, _, hsp, _⟩ := mem_bDom.mp h
    refine le_trans ?_ (le_max_right ..)
    linarith only [hsp, mul_le_mul_of_nonneg_left hp hs]

lemma bDom_norm {x : BCoord} (h : x ∈ bDom a d) : ‖x‖ ≤ max d 2 := by
  obtain ⟨hs, hp, hn, hd, _, hb⟩ := mem_bDom.mp h
  simp only [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg hp]
  exact max_le (bDom_s_le h) <| max_le (hn.lt.le.trans (le_max_right ..)) <|
    max_le (hn.norm (slab_sh.mp hd.slab))
      (hb.trans ((min_le_right ..).trans (one_le_two.trans (le_max_right ..))))

lemma axisDom_canon (hz : punct d z) : (rz z, sh (rz z)⁻¹ z) ∈ axisDom d := by
  refine mem_axisDom.mpr ⟨hz.2.le, ann_zero_iff.mpr ?_, ?_⟩
  · rw [rz_sh (inv_nonneg.mpr hz.2.le), inv_mul_cancel₀ hz.2.ne']
    norm_num
  · rw [sh_sh_inv hz.2.ne']
    exact hz.1

lemma farDom_canon (hz : slab d z) : ((kap 1 z)⁻¹, sh (kap 1 z)⁻¹ z) ∈ farDom d := by
  refine mem_farDom.mpr ⟨inv_nonneg.mpr (kap_one_pos z).le, ?_, slab_sh.mpr hz⟩
  simpa only [one_div] using ann_normalize zero_le_one (kap_one_pos z)

lemma bDom_canon (hb : bOK a b) (hz : diamond d z) :
    (rho b z, frac b z, base b z, b) ∈ bDom a d := by
  rw [mem_bDom, sh_base hb.1, rho_mul_frac hb.1]
  exact ⟨(rho_pos hb.1 z).le, (frac_pos hb.1 z).le, ann_base hb.1 z, hz, hb.pow_le, hb.2⟩

lemma axisDom_normalize (h : (s, z) ∈ axisDom d) :
    (s * rz z, sh (rz z)⁻¹ z) ∈ axisDom d := by
  obtain ⟨hs, hn, hd⟩ := mem_axisDom.mp h
  rw [mem_axisDom, sh_sh, mul_inv_cancel_right₀ hn.rz_pos.ne']
  refine ⟨mul_nonneg hs (rz_nonneg z), ann_zero_iff.mpr ?_, hd⟩
  rw [rz_sh (inv_nonneg.mpr hn.rz_pos.le), inv_mul_cancel₀ hn.rz_pos.ne']
  norm_num

lemma farDom_normalize (h : (p, z) ∈ farDom d) :
    (p / kap p z, sh (kap p z)⁻¹ z) ∈ farDom d := by
  obtain ⟨hp, hn, hd⟩ := mem_farDom.mp h
  exact ⟨div_nonneg hp hn.kap_pos.le, ann_normalize hp hn.kap_pos, slab_sh.mpr hd⟩

lemma bDom_normalize (h : (s, p, z, b) ∈ bDom a d) :
    (s * kap p z, p / kap p z, sh (kap p z)⁻¹ z, b) ∈ bDom a d := by
  obtain ⟨hs, hp, hn, hd, hsp, hb⟩ := mem_bDom.mp h
  rw [mem_bDom, sh_sh, mul_inv_cancel_right₀ hn.kap_pos.ne',
    mul_assoc, mul_div_cancel₀ _ hn.kap_pos.ne']
  exact ⟨mul_nonneg hs hn.kap_pos.le, div_nonneg hp hn.kap_pos.le, ann_normalize hp hn.kap_pos,
    hd, hsp, hb⟩

lemma bDom_mono_s {s' : ℝ} (h : (s, p, z, b) ∈ bDom a d) (hl : 0 ≤ s') (hr : s' ≤ s) :
    (s', p, z, b) ∈ bDom a d := by
  obtain ⟨_, hp, hn, hd, hsp, hb⟩ := mem_bDom.mp h
  exact ⟨hl, hp, hn, diamond_sh_mono hl hr hd,
    (mul_le_mul_of_nonneg_right hr hp).trans hsp, hb⟩

lemma bDom_mono_p {p' : ℝ} (h : (s, p, z, b) ∈ bDom a d) (hp : p ≤ 1/2)
    (hl : 0 ≤ p') (hr : p' ≤ p) : (s, p', z, b) ∈ bDom a d := by
  obtain ⟨hs, _, hn, hd, hsp, hb⟩ := mem_bDom.mp h
  exact ⟨hs, hl, (hn.to_zero hp).of_zero (hr.trans_lt hn.lt), hd,
    (mul_le_mul_of_nonneg_left hr hs).trans hsp, hb⟩

lemma bDom_mono_b {b' : ℝ} (h : (s, p, z, b) ∈ bDom a d) (hb : |b'| ≤ |b|) :
    (s, p, z, b') ∈ bDom a d := by
  obtain ⟨hs, hp, hn, hd, hsp, he⟩ := mem_bDom.mp h
  exact ⟨hs, hp, hn, hd, hsp, hb.trans he⟩

lemma farDom_mono_p {p' : ℝ} (h : (p, z) ∈ farDom d) (hp : p ≤ 1/2)
    (hl : 0 ≤ p') (hr : p' ≤ p) : (p', z) ∈ farDom d := by
  obtain ⟨_, hn, hd⟩ := mem_farDom.mp h
  exact ⟨hl, (hn.to_zero hp).of_zero (hr.trans_lt hn.lt), hd⟩

lemma axisDom_near (h : (s, z) ∈ axisDom d) :
    ∀ᶠ x : ℝ × V 4 in 𝓝 (s, z), 0 ≤ x.1 → x ∈ axisDom d := by
  obtain ⟨_, hn, hd⟩ := mem_axisDom.mp h
  filter_upwards [(continuous_snd.tendsto (s, z)).eventually hn.eventually_right,
    (continuous_sh.tendsto _).eventually hd.eventually] with x h₁ h₂ hs using ⟨hs, h₁, h₂⟩

lemma farDom_near (h : (p, z) ∈ farDom d) :
    ∀ᶠ x : ℝ × V 4 in 𝓝 (p, z), 0 ≤ x.1 → x ∈ farDom d := by
  obtain ⟨_, hn, hd⟩ := mem_farDom.mp h
  filter_upwards [hn.eventually, (continuous_snd.tendsto (p, z)).eventually hd.eventually]
    with x h₁ h₂ hp using ⟨hp, h₁, h₂⟩

lemma bDom_near (h : (s, p, z, b) ∈ bDom a d) (hsp : s*p < 1) :
    ∀ᶠ x : BCoord in 𝓝 (s, p, z, b), 0 ≤ x.1 → 0 ≤ x.2.1 → |x.2.2.2| ≤ min a 1 → x ∈ bDom a d := by
  obtain ⟨_, _, hn, hd, _, _⟩ := mem_bDom.mp h
  filter_upwards [((continuous_snd.fst.prodMk continuous_snd.snd.fst).tendsto (s, p, z, b)).eventually
    hn.eventually, ((continuous_sh.comp (continuous_fst.prodMk continuous_snd.snd.fst)).tendsto
    (s, p, z, b)).eventually hd.eventually, ((continuous_fst.mul continuous_snd.fst).tendsto
    (s, p, z, b)).eventually (ge_mem_nhds hsp)]
    with x h₁ h₂ h₃ hs hp hb using ⟨hs, hp, h₁, h₂, h₃, hb⟩

lemma bDom_axis (ha : 0 ≤ a) (h : (s, z) ∈ axisDom d) : (s, 0, z, 0) ∈ bDom a d := by
  obtain ⟨hs, hn, hd⟩ := mem_axisDom.mp h
  rw [mem_bDom, mul_zero, abs_zero]
  exact ⟨hs, le_rfl, hn, hd, zero_le_one, le_min ha zero_le_one⟩

lemma bDom_far (ha : 0 ≤ a) (h : (p, z) ∈ farDom d) : (0, p, z, 0) ∈ bDom a d := by
  obtain ⟨hp, hn, hd⟩ := mem_farDom.mp h
  rw [mem_bDom, zero_mul, abs_zero, diamond_sh_zero]
  exact ⟨le_rfl, hp, hn, hd, zero_le_one, le_min ha zero_le_one⟩

lemma bDom_outer (ha : 0 < a) (h : (s, z) ∈ axisDom d) :
    ∀ᶠ b : ℝ in 𝓝 0, (s, b^4/s, z, b) ∈ bDom a d := by
  have ht : Tendsto (fun b => (s, b^4/s, z, b)) (𝓝 0) (𝓝 (s, 0, z, (0:ℝ))) := by
    have h' : Continuous (fun b => (s, b^4/s, z, b)) :=
      continuous_const.prodMk (((continuous_id'.pow _).div_const _).prodMk
        (continuous_const.prodMk continuous_id'))
    simpa using h'.tendsto 0
  filter_upwards [ht.eventually (bDom_near (bDom_axis ha.le h) (by simp)),
    continuous_abs.continuousAt.eventually (ge_mem_nhds (show |(0:ℝ)| < min a 1 by simp [ha]))]
    with b he hb using he h.1 (div_nonneg (by positivity) h.1) hb

lemma bDom_inner (ha : 0 < a) (h : (p, z) ∈ farDom d) :
    ∀ᶠ b : ℝ in 𝓝 0, (b^4/p, p, z, b) ∈ bDom a d := by
  have ht : Tendsto (fun b => (b^4/p, p, z, b)) (𝓝 0) (𝓝 (0, p, z, (0:ℝ))) := by
    have h' : Continuous (fun b => (b^4/p, p, z, b)) :=
      ((continuous_id'.pow _).div_const _).prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_id'))
    simpa using h'.tendsto 0
  filter_upwards [ht.eventually (bDom_near (bDom_far ha.le h) (by simp)),
    continuous_abs.continuousAt.eventually (ge_mem_nhds
      (show |(0:ℝ)| < min a 1 by simp [ha]))]
    with b he hb using he (div_nonneg (by positivity) h.1) h.1 hb

lemma slab.eventually_inner (h : slab d z) :
    ∀ᶠ b : ℝ in 𝓝 0, diamond d (sh (b^4) z) := by
  have ht : Tendsto (fun b : ℝ => b^4) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun b : ℝ => b^4) := continuous_id'.pow _
    simpa using hc.tendsto 0
  exact ht.eventually h.eventually_diamond

end Stab.Laser.Polar
end

/-! ## Tame calculus

Some unit-cost wrappers and consequences of JAt's rules. -/

section
namespace Ultra.JAt

open Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {X E F G : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {s : Prop} {β : Budget} {x : Hy X}

theorem const1 (c : E) : JAt s β 1 (fun _ => c) x :=
  .const (β.bound_one.mpr (β.const _))

theorem bilinear1 {f : Hy (X → E)} {g : Hy (X → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : JAt s β 1 f x) (hg : JAt s β 1 g x) :
    JAt s β 1 (fun y => L (f y) (g y)) x := by
  simpa only [mul_one] using hf.bilinear L hg

theorem clm_apply1 {f : Hy (X → E →L[ℝ] F)} {g : Hy (X → E)}
    (hf : JAt s β 1 f x) (hg : JAt s β 1 g x) :
    JAt s β 1 (fun y => f y (g y)) x := by
  simpa only [mul_one] using hf.clm_apply hg

theorem smul1 {f : Hy (X → ℝ)} {g : Hy (X → E)}
    (hf : JAt s β 1 f x) (hg : JAt s β 1 g x) :
    JAt s β 1 (fun y => f y • g y) x := by
  simpa only [mul_one] using hf.smul hg

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (X → R)}

theorem mul1 (hf : JAt s β 1 f x) (hg : JAt s β 1 g x) :
    JAt s β 1 (fun y => f y * g y) x := by
  simpa only [mul_one] using hf.mul hg

theorem pow1 (hf : JAt s β 1 f x) (n : ℕ) :
    JAt s β 1 (fun y => f y ^ n) x := by
  simpa only [one_pow] using hf.pow n

end

variable {f g : Hy (X → ℝ)}

theorem val1 (hf : JAt s β 1 f x) : f x ≲[β] 1 := by
  ugrow [hf.val]

theorem inv1 (hf : JAt s β 1 f x) (h : 1 ≲[β] f x) :
    JAt s β 1 (fun y => (f y)⁻¹) x := by
  have h' : 1 ≲[β] ‖f x‖ := by ugrow [h]
  simpa only [inv_one] using hf.inv (h'.nz (.of_forall one_ne_zero)) h'

theorem div1 (hf : JAt s β 1 f x) (hg : JAt s β 1 g x) (h : 1 ≲[β] g x) :
    JAt s β 1 (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul1 (hg.inv1 h)

private theorem ratio_comp (hf : JAt s β 1 f x) (h : 1 ≲[β] f x)
    {r : ℝ → ℝ} (hr : ContDiffAt ℝ ∞ r 1) :
    JAt s β 1 (fun y => r (f y / f x)) x :=
  (hf.div1 (.const hf.val) h).comp_left <|
    of_compact isCompact_singleton (by rintro _ rfl; exact hr)
      ((h.nz (.of_forall one_ne_zero)).mono fun h' => div_self h')

theorem sqrt1 (hf : JAt s β 1 f x) (hn : Ev (0 ≤ f x)) (h : 1 ≲[β] f x) :
    JAt s β 1 (fun y => √(f y)) x := by
  have h' := h.nz (.of_forall one_ne_zero)
  have hr : ContDiffAt ℝ ∞ Real.sqrt 1 := contDiffAt_id.sqrt one_ne_zero
  have hb : ‖√(f x)‖ ≲[β] 1 := by ugrow [hf.val, hn]
  refine ((hf.ratio_comp h hr).mul1 (.const hb)).congr ?_
  filter_upwards [hn, h'] with i hi hi'
  have hs : √(f x) ≠ 0 := (Real.sqrt_pos.mpr (hi.lt_of_ne hi'.symm)).ne'
  exact Eventually.of_forall fun y => (by beta_reduce; rw [Real.sqrt_div' _ hi, div_mul_cancel₀ _ hs])

theorem log1 (hf : JAt s β 1 f x) (h : 1 ≲[β] f x) :
    JAt s β 1 (fun y => Real.log (f y)) x := by
  have h' := h.nz (.of_forall one_ne_zero)
  have hr : ContDiffAt ℝ ∞ Real.log 1 := contDiffAt_id.log one_ne_zero
  have hb : ‖Real.log (f x)‖ ≲[β] 1 := by
    have ht : |f x| + |f x|⁻¹ ≲[β] 1 := by ugrow [hf.val, h]
    refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) ht
    filter_upwards [h'] with i hi
    rw [Real.norm_eq_abs, ← Real.log_abs (f x)]
    have hp := abs_pos.mpr hi
    have hn := inv_pos.mpr hp
    have hh := Real.log_le_sub_one_of_pos hn
    rw [Real.log_inv] at hh
    exact abs_le.mpr ⟨by linarith only [hh, hp],
      by linarith only [Real.log_le_sub_one_of_pos hp, hn]⟩
  refine ((hf.ratio_comp h hr).add (.const hb)).congr ?_
  filter_upwards [h', (hf.jet 0).cd] with i hi hc
  filter_upwards [hc.continuousAt.eventually_ne hi] with y hy
  rw [Real.log_div hy hi, sub_add_cancel]

variable {n : ℕ}

theorem sp1 {z : Hy (X → V (n+1))} (hz : JAt s β 1 z x) :
    JAt s β 1 (fun y => sp (z y)) x :=
  hz.map (spCLM n)

theorem tx1 {z : Hy (X → V n)} (hf : JAt s β 1 f x) (hz : JAt s β 1 z x) :
    JAt s β 1 (fun y => tx (f y) (z y)) x :=
  (hf.prodMk hz).map (txCLE n).toContinuousLinearMap

theorem dotProduct1 {z w : Hy (X → V n)} (hz : JAt s β 1 z x) (hw : JAt s β 1 w x) :
    JAt s β 1 (fun y => z y ⬝ᵥ w y) x :=
  .sum fun i _ => (hz.apply i).mul1 (hw.apply i)

theorem rad_sq1 {z : Hy (X → V n)} (hz : JAt s β 1 z x) :
    JAt s β 1 (fun y => rad (z y)^2) x := by
  simp only [rad_sq]
  exact hz.dotProduct1 hz

theorem rad1 {z : Hy (X → V n)} (hz : JAt s β 1 z x) (h : 1 ≲[β] rad (z x)) :
    JAt s β 1 (fun y => rad (z y)) x := by
  apply (hz.dotProduct1 hz).sqrt1
  · simp only [← rad_sq]
    exact .of_forall (sq_nonneg _)
  · simp only [← rad_sq]
    ugrow [h]

theorem dir1 {z : Hy (X → V n)} (hz : JAt s β 1 z x) (h : 1 ≲[β] rad (z x)) :
    JAt s β 1 (fun y => dir (z y)) x :=
  ((hz.rad1 h).inv1 h).smul1 hz

open Stab.Laser.Polar

variable {z : Hy (X → V 4)}

theorem rz_sq1 (hz : JAt s β 1 z x) :
    JAt s β 1 (fun y => rz (z y)^2) x :=
  hz.sp1.rad_sq1

theorem rz1 (hz : JAt s β 1 z x) (h : 1 ≲[β] rz (z x)) :
    JAt s β 1 (fun y => rz (z y)) x :=
  hz.sp1.rad1 h

theorem sh1 (hf : JAt s β 1 f x) (hz : JAt s β 1 z x) :
    JAt s β 1 (fun y => sh (f y) (z y)) x :=
  (hz.apply 0).tx1 (hf.smul1 hz.sp1)

theorem kap1 (hf : JAt s β 1 f x) (hz : JAt s β 1 z x) (h : 1 ≲[β] kap (f x) (z x)) :
    JAt s β 1 (fun y => kap (f y) (z y)) x := by
  apply (hz.rz_sq1.add (hf.pow1 2)).sqrt1
  · exact .of_forall (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · simp only [← kap_sq]
    ugrow [h]

theorem rho1 (hf : JAt s β 1 f x) (hz : JAt s β 1 z x) (h : 1 ≲[β] rho (f x) (z x)) :
    JAt s β 1 (fun y => rho (f y) (z y)) x :=
  (hf.pow1 4).kap1 hz h

open Stab.Laser

theorem p1 {r : ℝ → E} {d : ℕ} (hf : JAt s β 1 f x) (hr : P1 d r) :
    JAt s β 1 (fun y => r (f y)) x := by
  obtain ⟨c, hr⟩ := hr
  simp only [hr]
  exact .sum fun i _ => (hf.pow1 i).smul1 (.const1 _)

/-- Pair of identity jets from separate point bounds. -/
theorem id_prod {y : Hy E} (hx : ‖x‖ ≲[β] 1) (hy : ‖y‖ ≲[β] 1) :
    JAt s β 1 (fun z => z) (x, y) := by
  apply JAt.id
  simp only [Prod.norm_def]
  exact β.bound_one.mpr (β.max_ok (β.bound_one.mp hx) (β.bound_one.mp hy))

variable {y : Hy E}

theorem id_center : JAt s β 1 (fun z => z - x) x := by
  simp only [sub_eq_neg_add]
  exact comp_add_left (-x) (f := fun z => z) (.id (by simp only [neg_add_cancel]; ugrow []))

theorem pre_fst {A : Hy ℝ} {f : Hy (X → F)} (hf : JAt s β A f x) :
    JAt s β A (fun z : X × E => f z.1) (x, y) :=
  hf.comp_centered (f := Prod.fst) (id_center (x := (x, y))).fst

theorem pre_snd {A : Hy ℝ} {f : Hy (E → F)} (hf : JAt s β A f y) :
    JAt s β A (fun z : X × E => f z.2) (x, y) :=
  hf.comp_centered (f := Prod.snd) (id_center (x := (x, y))).snd

end Ultra.JAt
end

section
namespace Stab.Laser.Polar

open Filter Set Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {β : Budget} {a : Hy ℝ} {d : ℝ}

private theorem bound_const {E : Type} [NormedAddCommGroup E] {x : Hy E} {c : ℝ}
    (h : Ev (‖x‖ ≤ c)) : ‖x‖ ≲[β] 1 :=
  (.trans (.of_le (.of_forall (norm_nonneg _)) h) (β.bound_one.mpr (β.const c)))

lemma axis_bound {x : Hy (ℝ × V 4)} (h : Ev (x ∈ axisDom d)) : ‖x‖ ≲[β] 1 :=
  bound_const (h.mono fun hx => axisDom_norm hx)

lemma far_bound {x : Hy (ℝ × V 4)} (h : Ev (x ∈ farDom d)) : ‖x‖ ≲[β] 1 :=
  bound_const (h.mono fun hx => farDom_norm hx)

lemma b_bound {x : Hy BCoord} (h : Ev (x ∈ bDom a d)) : ‖x‖ ≲[β] 1 :=
  bound_const (h.mono fun hx => bDom_norm hx)

lemma diamond_bound {z : Hy (V 4)} (h : Ev (diamond d z)) : ‖z‖ ≲[β] 1 :=
  bound_const (h.mono fun hz => hz.norm.le)

lemma ann_rz_bound {z : Hy (V 4)} (h : Ev (ann 0 z)) : 1 ≲[β] rz z := by
  refine .trans (y := 1/2) (by ugrow []) ?_
  exact .of_le (.of_forall (by norm_num)) (h.mono fun hz => (ann_zero_iff.mp hz).1.le)

lemma ann_kap_bound {p : Hy ℝ} {z : Hy (V 4)} (h : Ev (ann p z)) : 1 ≲[β] kap p z := by
  refine .trans (y := 1/2) (by ugrow []) ?_
  exact .of_le (.of_forall (by norm_num)) (h.mono fun hz => hz.kap_lower.le)

lemma one_kap_bound (z : Hy (V 4)) : 1 ≲[β] kap 1 z :=
  .of_le (.of_forall zero_le_one) (.of_forall (le_kap ..))

/-- Bounds for the two logs at the canonical section. -/
lemma log_bound {b : Hy ℝ} {z : Hy (V 4)}
    (hb : Ev (bOK a b)) (hz : Ev (diamond d z)) (hl : Real.log b ≲[β] 1) :
    Real.log (rho b z) ≲[β] 1 ∧ Real.log (frac b z) ≲[β] 1 := by
  have hc : Ev (bOK a b ∧ diamond d z) := hb.and hz
  have he : Ev (Real.log (rho b z) + Real.log (frac b z) = 4 * Real.log b) := by
    filter_upwards [hb] with i hi
    rw [← Real.log_mul (rho_pos hi.1 z).ne' (frac_pos hi.1 z).ne',
      rho_mul_frac hi.1, Real.log_pow]
    norm_num
  have hr : Ev (Real.log (rho b z) ≤ d) := by
    filter_upwards [hc] with i hi
    linarith only [Real.log_le_sub_one_of_pos (rho_pos hi.1.1 z), rho_upper b z,
      hi.1.pow_le, hi.2.rz, hi.2.pos]
  have hf : Ev (Real.log (frac b z) ≤ 0) :=
    hb.mono fun h => Real.log_nonpos (frac_pos h.1 _).le (frac_le_one h.1 _)
  have hm : Ev (4 * Real.log b ≤ Real.log (rho b z)) := by
    filter_upwards [he, hf] with i h₁ h₂
    rw [← h₁]
    exact add_le_of_nonpos_right h₂
  have h₁ : Real.log (rho b z) ≲[β] 1 := by ugrow [hr, hm, hl]
  exact ⟨h₁, by ugrow [he, h₁, hl]⟩

end Stab.Laser.Polar
end

/-! ## Chart calculus -/

section
namespace Stab.Laser.Polar.LogChart

open Filter Set Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed

variable {X Y L M E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {β : Budget} {s : Hy (Set X)} {f g : Hy (X × L → E)}

theorem of_base {f : Hy (X → E)} (h : ∀ x : Hy X, Ev (x ∈ s) → TameAt β f x) :
    LogChart β s (fun p : X × L => f p.1) :=
  ⟨⟨0, .of_forall (by intro i x hx u v; exact P1.const (f x))⟩,
    fun _ he x hx _ _ => ((h x hx).mono_budget he).pre_fst⟩

theorem coord : LogChart β s (fun p : X × L => p.2) :=
  ⟨⟨1, .of_forall (by intro i x hx u v; exact (P1.const u).add (P1.id.smul_const v))⟩,
    fun _ _ _ _ _ h => (JAt.id h).pre_snd⟩

theorem congr (hf : LogChart β s f) (h : Ev (∀ x ∈ s, ∀ u, g =ᶠ[𝓝 (x, u)] f)) :
    LogChart β s g := by
  obtain ⟨d, hd⟩ := hf.lines
  refine ⟨⟨d, ?_⟩, fun γ he x hx u hu => (hf.tame γ he x hx u hu).congr ?_⟩
  · filter_upwards [hd, h] with i hi hi' x hx u v
    exact (hi x hx u v).congr (fun _ => (hi' x hx _).eq_of_nhds.symm)
  · filter_upwards [hx, h] with i hi hi' using hi' _ hi _

theorem pull {t : Hy (Set Y)} {g : Hy (Y × M → E)} (hg : LogChart β t g)
    (φ : Hy (X × L → Y × M))
    (lines : Ev (∀ x ∈ s, ∀ u v : L, ∃ y ∈ t, ∃ w z : M,
      ∀ r : ℝ, φ (x, u + r • v) = (y, w + r • z)))
    (tame : ∀ γ ≥ β, ∀ x : Hy X, Ev (x ∈ s) →
      ∀ u : Hy L, ‖u‖ ≲[γ] 1 → TameAt γ φ (x, u)) :
    LogChart β s (fun p => g (φ p)) := by
  obtain ⟨d, hd⟩ := hg.lines
  refine ⟨⟨d, ?_⟩, ?_⟩
  · filter_upwards [hd, lines] with i hi hi' x hx u v
    obtain ⟨y, hy, w, z, h⟩ := hi' x hx u v
    simp only [h]
    exact hi y hy w z
  · intro γ he x hx u hu
    have hφ := tame γ he x hx u hu
    have hm : Ev ((φ (x, u)).1 ∈ t) := by
      filter_upwards [lines, hx] with i hi hi'
      obtain ⟨y, hy, w, z, h⟩ := hi x hi' u 0
      have : φ (x, u) = (y, w) := by simpa using h 0
      rw [this]
      exact hy
    exact hφ.comp_left (hg.tame γ he _ hm _ hφ.snd.val)

theorem pull_base {t : Hy (Set Y)} {g : Hy (Y × L → E)} (hg : LogChart β t g)
    (φ : Hy (X → Y)) (hm : Ev (MapsTo φ s t))
    (hφ : ∀ x : Hy X, Ev (x ∈ s) → TameAt β φ x) :
    LogChart β s (fun p : X × L => g (φ p.1, p.2)) := by
  apply hg.pull (fun p => (φ p.1, p.2))
  · filter_upwards [hm] with i hi x hx u v using ⟨_, hi hx, u, v, fun _ => rfl⟩
  · exact fun _ he x hx _ hu =>
      ((hφ x hx).mono_budget he).pre_fst.prodMk (JAt.id hu).pre_snd

theorem const {c : Hy E} (hc : ‖c‖ ≲[β] 1) :
    LogChart β s (fun _ : X × L => c) :=
  of_base (f := fun _ => c) fun _ _ => .const hc

theorem zero : LogChart β s (fun _ : X × L => (0 : E)) :=
  const (β.bound_one.mpr (β.const _))

theorem prodMk {g : Hy (X × L → F)} (hf : LogChart β s f) (hg : LogChart β s g) :
    LogChart β s (fun p => (f p, g p)) := by
  obtain ⟨d, hd⟩ := hf.lines
  obtain ⟨e, he⟩ := hg.lines
  refine ⟨⟨max d e, ?_⟩, fun γ h x hx u hu =>
    (hf.tame γ h x hx u hu).prodMk (hg.tame γ h x hx u hu)⟩
  filter_upwards [hd, he] with i hi hi' x hx u v
  exact ((hi x hx u v).mono (le_max_left ..)).prodMk ((hi' x hx u v).mono (le_max_right ..))

theorem map (A : E →L[ℝ] F) (hf : LogChart β s f) :
    LogChart β s (fun p => A (f p)) := by
  obtain ⟨d, hd⟩ := hf.lines
  refine ⟨⟨d, ?_⟩, fun γ h x hx u hu => (hf.tame γ h x hx u hu).map A⟩
  filter_upwards [hd] with i hi x hx u v using (hi x hx u v).clm A

theorem fst {f : Hy (X × L → E × F)} (hf : LogChart β s f) :
    LogChart β s (fun p => (f p).1) :=
  hf.map (.fst ℝ E F)

theorem snd {f : Hy (X × L → E × F)} (hf : LogChart β s f) :
    LogChart β s (fun p => (f p).2) :=
  hf.map (.snd ℝ E F)

theorem add (hf : LogChart β s f) (hg : LogChart β s g) :
    LogChart β s (fun p => f p + g p) :=
  (hf.prodMk hg).map (ContinuousLinearMap.fst ℝ E E + .snd ℝ E E)

theorem neg (hf : LogChart β s f) :
    LogChart β s (fun p => -f p) :=
  hf.map (-ContinuousLinearMap.id ℝ E)

theorem sub (hf : LogChart β s f) (hg : LogChart β s g) :
    LogChart β s (fun p => f p - g p) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem bilinear {g : Hy (X × L → F)} (A : E →L[ℝ] F →L[ℝ] G)
    (hf : LogChart β s f) (hg : LogChart β s g) :
    LogChart β s (fun p => A (f p) (g p)) := by
  obtain ⟨d, hd⟩ := hf.lines
  obtain ⟨e, he⟩ := hg.lines
  refine ⟨⟨d+e, ?_⟩, fun γ h x hx u hu =>
    (hf.tame γ h x hx u hu).bilinear1 A (hg.tame γ h x hx u hu)⟩
  filter_upwards [hd, he] with i hi hi' x hx u v
  exact (hi x hx u v).bilinear (hi' x hx u v)
    ((ContinuousLinearMap.coeLM ℝ).comp A.toLinearMap)

theorem smul {f : Hy (X × L → ℝ)} (hf : LogChart β s f) (hg : LogChart β s g) :
    LogChart β s (fun p => f p • g p) :=
  hf.bilinear (.lsmul ℝ ℝ) hg

theorem mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (X × L → R)}
    (hf : LogChart β s f) (hg : LogChart β s g) :
    LogChart β s (fun p => f p * g p) :=
  hf.bilinear (.mul ℝ R) hg

theorem clm_apply {f : Hy (X × L → E →L[ℝ] F)} (hf : LogChart β s f)
    (hg : LogChart β s g) :
    LogChart β s (fun p => f p (g p)) :=
  hf.bilinear (.id ℝ _) hg

theorem sum {ι : Type*} {t : Finset ι} {f : Hy (ι → X × L → E)}
    (hf : ∀ i ∈ t, LogChart β s (f i)) :
    LogChart β s (fun p => ∑ i ∈ t, f i p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun j hj => hf _ (Finset.mem_insert_of_mem hj))

theorem p1 {f : Hy (X × L → ℝ)} (hf : LogChart β s f) {r : ℝ → E} {d : ℕ} (hr : P1 d r) :
    LogChart β s (fun p => r (f p)) := by
  obtain ⟨e, he⟩ := hf.lines
  refine ⟨⟨d*e, ?_⟩, fun γ h x hx u hu => (hf.tame γ h x hx u hu).p1 hr⟩
  filter_upwards [he] with i hi x hx u v using hr.comp (hi x hx u v)

/-- Polynomiality on all vertical lines (even outside the domain)
lets us check tameness on constant slices only. -/
theorem of_global {f : Hy (X × ℝ → E)}
    (hp : ∃ d : ℕ, Ev (∀ x, P1 d (fun t => f (x, t))))
    (ht : ∀ t : ℝ, ∀ x : Hy X, Ev (x ∈ s) → TameAt β (fun y => f (y, t)) x) :
    LogChart β s f := by
  obtain ⟨d, hp⟩ := hp
  have hi (i : ℕ) : LogChart β s (fun p : X × ℝ => f (p.1, i)) :=
    of_base (ht i)
  have h : LogChart β s
      (fun p : X × ℝ => ∑ i ∈ Finset.range (d+1), P1.pw d i p.2 • f (p.1, i)) :=
    sum fun i hi' => (coord.p1 (P1.pw_poly (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')))).smul
      (hi i)
  refine h.congr ?_
  filter_upwards [hp] with i hi' x hx u
  exact Eventually.of_forall fun p => (hi' p.1).interp p.2

theorem union {t : Hy (Set X)} (hs : LogChart β s f) (ht : LogChart β t f) :
    LogChart β (s ∪ t) f := by
  obtain ⟨d, hd⟩ := hs.lines
  obtain ⟨e, he⟩ := ht.lines
  refine ⟨⟨max d e, ?_⟩, fun γ h x hx u hu => ?_⟩
  · filter_upwards [hd, he] with i hi hi' x hx u v
    rcases hx with hx | hx
    · exact (hi x hx u v).mono (le_max_left ..)
    · exact (hi' x hx u v).mono (le_max_right ..)
  · rcases ev_or.mp (show Ev (x ∈ s ∨ x ∈ t) from hx) with hx | hx
    · exact hs.tame γ h x hx u hu
    · exact ht.tame γ h x hx u hu

theorem extend {t : Hy (Set X)} (hf : LogChart β t f)
    (h : Ev (∀ x ∈ s, x ∉ t → ∀ u, f =ᶠ[𝓝 (x, u)] fun _ => 0)) : LogChart β s f := by
  have hz : LogChart β (s \ t) f :=
    zero.congr (h.mono fun h' x hx => h' x hx.1 hx.2)
  refine (hz.union hf).mono (.of_forall ?_)
  intro i x hx
  by_cases hxt : x ∈ t
  · exact .inr hxt
  · exact .inl ⟨hx, hxt⟩

/-- Polynomiality of a directional derivative; the direction need
only point forward into the base domain. -/
theorem p1_direction {s : Set X} {x : X} {f : X × L → E} {d : ℕ}
    (hf : ∀ x ∈ s, ∀ u v : L, P1 d (fun t => f (x, u+t•v))) (hx : x ∈ s)
    (hd : ∀ u, DifferentiableAt ℝ f (x, u))
    (e : X × L) (he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e.1 ∈ s)
    (u v : L) : P1 d (fun t => fderiv ℝ f (x, u+t•v) e) := by
  refine P1.of_tendsto (l := atTop) (u := fun (r : ℝ) t =>
    r • (f ((x, u+t•v) + r⁻¹ • e) - f (x, u+t•v))) ?_ (fun t => ?_)
  · filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually he] with r hr
    apply P1.const_smul
    refine P1.sub ?_ (hf x hx u v)
    refine (hf _ hr (u + r⁻¹ • e.2) v).congr fun t => ?_
    rw [add_right_comm]
    rfl
  · exact (hd _).hasFDerivAt.lim e (c := id)
      (tendsto_atTop_mono (fun r => le_abs_self r) tendsto_id)

theorem direction (hf : LogChart β s f) (e : X × L)
    (he : Ev (∀ x ∈ s, ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • e.1 ∈ s)) :
    LogChart β s (fun p => fderiv ℝ f p e) := by
  obtain ⟨d, hd⟩ := hf.lines
  refine ⟨⟨d, ?_⟩, fun γ h x hx u hu =>
    (hf.tame γ h x hx u hu).fderiv.clm_apply1 (.const1 _)⟩
  filter_upwards [hd, he, hf.smooth] with i hi hi' hs x hx
  exact p1_direction hi hx (fun u => (hs x hx u).differentiableAt (by simp)) e (hi' x hx)

end Stab.Laser.Polar.LogChart
end

section
namespace Stab.Laser.Polar.LogChart

open Filter Set Ultra
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! ### Substituting normalized coordinates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {β : Budget} {a : Hy ℝ} {d : ℝ}
variable {f : Hy ((ℝ × V 4) × ℝ → E)}

theorem axis_normalize (h : LogChart β (axisDom d) f) :
    LogChart β (axisDom d) (fun p : (ℝ × V 4) × ℝ =>
      let k := rz p.1.2
      f ((p.1.1 * k, sh k⁻¹ p.1.2), p.2 + Real.log k)) := by
  refine h.pull _ ?_ ?_
  · exact .of_forall (by
      intro i x hx u v
      refine ⟨_, axisDom_normalize hx, u + Real.log (rz x.2), v, fun r => ?_⟩
      rw [add_right_comm])
  · intro γ _ x hx u hu
    have hp : TameAt γ (fun p => p) (x, u) := .id_prod (axis_bound hx) hu
    have hb : 1 ≲[γ] rz x.2 := ann_rz_bound (hx.mono fun hx => hx.2.1)
    have hk := hp.fst.snd.rz1 hb
    exact ((hp.fst.fst.mul1 hk).prodMk ((hk.inv1 hb).sh1 hp.fst.snd)).prodMk
      (hp.snd.add (hk.log1 hb))

theorem far_normalize (h : LogChart β (farDom d) f) :
    LogChart β (farDom d) (fun p : (ℝ × V 4) × ℝ =>
      let k := kap p.1.1 p.1.2
      f ((p.1.1 / k, sh k⁻¹ p.1.2), p.2 - Real.log k)) := by
  refine h.pull _ ?_ ?_
  · exact .of_forall (by
      intro i x hx u v
      refine ⟨_, farDom_normalize hx, u - Real.log (kap x.1 x.2), v, fun r => ?_⟩
      rw [add_sub_right_comm])
  · intro γ _ x hx u hu
    have hp : TameAt γ (fun p => p) (x, u) := .id_prod (far_bound hx) hu
    have hb : 1 ≲[γ] kap x.1 x.2 := ann_kap_bound (hx.mono fun hx => hx.2.1)
    have hk := hp.fst.fst.kap1 hp.fst.snd hb
    exact ((hp.fst.fst.div1 hk hb).prodMk ((hk.inv1 hb).sh1 hp.fst.snd)).prodMk
      (hp.snd.sub (hk.log1 hb))

theorem b_normalize {f : Hy (BCoord × ℝ × ℝ → E)} (h : LogChart β (bDom a d) f) :
    LogChart β (bDom a d) (fun p : BCoord × ℝ × ℝ =>
      let k := kap p.1.2.1 p.1.2.2.1
      f ((p.1.1 * k, p.1.2.1 / k, sh k⁻¹ p.1.2.2.1, p.1.2.2.2),
        p.2.1 + Real.log k, p.2.2 - Real.log k)) := by
  refine h.pull _ ?_ ?_
  · exact .of_forall (by
      intro i x hx u v
      let k := Real.log (kap x.2.1 x.2.2.1)
      refine ⟨_, bDom_normalize hx, (u.1+k, u.2-k), v, fun r => ?_⟩
      exact Prod.ext rfl (Prod.ext (add_right_comm ..) (add_sub_right_comm ..)))
  · intro γ _ x hx u hu
    have hp : TameAt γ (fun p => p) (x, u) := .id_prod (b_bound hx) hu
    have hb : 1 ≲[γ] kap x.2.1 x.2.2.1 := ann_kap_bound (hx.mono fun hx => hx.2.2.1)
    have hk := hp.fst.snd.fst.kap1 hp.fst.snd.snd.fst hb
    have hz := (hk.inv1 hb).sh1 hp.fst.snd.snd.fst
    have hl := hk.log1 hb
    exact ((hp.fst.fst.mul1 hk).prodMk
      ((hp.fst.snd.fst.div1 hk hb).prodMk (hz.prodMk hp.fst.snd.snd.snd))).prodMk
        ((hp.snd.fst.add hl).prodMk (hp.snd.snd.sub hl))

end Stab.Laser.Polar.LogChart
end

namespace Stab.Laser.Polar

open Ultra
open scoped FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {β : Budget} {a : Hy ℝ} {d : ℝ}

/-- It suffices to check a chart formula on the canonical section. The full
formula holds after replacing the chart by its normalization. -/
theorem Axis.of_canon {g : Hy ((ℝ × V 4) × ℝ → E)} {f : Hy (V 4 → E)}
    (hg : LogChart β (axisDom d) g)
    (he : Ev (∀ z, punct d z →
      f z = g ((rz z, sh (rz z)⁻¹ z), Real.log (rz z)))) :
    Axis β d f := by
  refine ⟨_, hg.axis_normalize, ?_⟩
  filter_upwards [he] with i hi s z hz hs
  rw [hi _ (punct_of_axis hz hs), rz_sh hs.le, sh_sh, mul_inv_rev, inv_mul_cancel_right₀ hs.ne',
    Real.log_mul hs.ne' hz.2.1.rz_pos.ne']

theorem Far.of_canon {g : Hy ((ℝ × V 4) × ℝ → E)} {f : Hy (V 4 → E)}
    (hg : LogChart β (farDom d) g)
    (he : Ev (∀ z, slab d z →
      f z = g (((kap 1 z)⁻¹, sh (kap 1 z)⁻¹ z), Real.log ((kap 1 z)⁻¹)))) :
    Far β d f := by
  refine ⟨_, hg.far_normalize, ?_⟩
  filter_upwards [he] with i hi p z hz hp
  rw [hi _ (slab_sh.mpr hz.2.2), kap_far hp, inv_div, sh_sh,
    Real.log_div hp.ne' hz.2.1.kap_pos.ne']
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ hp.ne', one_div]

/-- Read a two-face chart on the canonical section. -/
def bEval (g : BCoord × ℝ × ℝ → E) (b : ℝ) (z : V 4) :=
  g ((rho b z, frac b z, base b z, b), Real.log (rho b z), Real.log (frac b z))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem BRep.canon {a b : ℝ} {g : BCoord × ℝ × ℝ → E} {f : ℝ → V 4 → E}
    (h : BRep a d f g) (hb : bOK a b) {z : V 4} (hz : diamond d z) :
    f b z = bEval g b z :=
  ((congrArg (f b) (sh_base hb.1 z)).symm).trans
    (h _ _ _ _ (bDom_canon hb hz) (rho_pos hb.1 z) (frac_pos hb.1 z) (rho_mul_frac hb.1 z))

theorem B.of_canon {g : Hy (BCoord × ℝ × ℝ → E)} {f : Hy (ℝ → V 4 → E)}
    (hg : LogChart β (bDom a d) g)
    (he : Ev (∀ b, bOK a b → ∀ z, diamond d z → f b z = bEval g b z)) :
    B β a d f := by
  refine ⟨_, hg.b_normalize, ?_⟩
  filter_upwards [he] with i hi s p z b hz hs hp hm
  have hk : 0 < kap p z := hz.2.2.1.kap_pos
  rw [hi _ (bOK_of_bDom hz hs hp hm) _ hz.2.2.2.1, bEval, rho_sh hs.le hm, frac_sh hs hm,
    base_sh hs hm, Real.log_mul hs.ne' hk.ne', Real.log_div hp.ne' hk.ne']

theorem LogChart.eval {g : Hy (BCoord × ℝ × ℝ → E)} (hg : LogChart β (bDom a d) g) :
    B β a d (bEval g) :=
  B.of_canon hg (.of_forall (by intros; rfl))

end Stab.Laser.Polar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
