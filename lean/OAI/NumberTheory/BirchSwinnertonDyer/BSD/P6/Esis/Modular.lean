module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Core
public import Mathlib.NumberTheory.Modular
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sector and cutoff

Tools to implement the Book theorems.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis

open Complex
namespace Sector

def wide : Set ℂ := {z | |z.re| < 3/4 ∧ 3/4 < z.im}

def narrow : Set ℂ := {z | |z.re| ≤ 1/2 ∧ 5/6 ≤ z.im}

lemma wide_open : IsOpen wide :=
  (isOpen_lt continuous_re.abs continuous_const).inter (isOpen_lt continuous_const continuous_im)

lemma narrow_closed : IsClosed narrow :=
  (isClosed_le continuous_re.abs continuous_const).inter (isClosed_le continuous_const continuous_im)

lemma sub : narrow ⊆ wide := by
  rintro z ⟨h, h'⟩
  exact ⟨h.trans_lt (by norm_num), lt_of_lt_of_le (by norm_num) h'⟩

variable {z : ℂ}

lemma pos (hz : z ∈ wide) : 0 < z.im := lt_trans (by norm_num) hz.2

lemma cover (hz : 0 < z.im) : ∃ γ : Mob, mz γ z ∈ narrow := by
  let w : UpperHalfPlane := ⟨z,hz⟩
  obtain ⟨γ,h⟩ := ModularGroup.exists_smul_mem_fd w
  use γ
  change mz γ w ∈ narrow
  rw [mz_smul]
  refine ⟨h.2, show 5/6 ≤ (γ • w).im from ?_⟩
  nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd h, (γ • w).im_pos]

lemma compact {s : Set ℂ} (hs : IsClosed s) (hs' : s ⊆ wide) (H : ℝ) :
    IsCompact (s ∩ {z | z.im ≤ H}) := by
  apply (isCompact_Icc.reProdIm isCompact_Icc
    (s := Icc (-(3/4)) (3/4)) (t := Icc (3/4) H)).of_isClosed_subset
      (hs.inter (isClosed_le continuous_im continuous_const))
  rintro z ⟨hz,hH⟩
  exact ⟨abs_le.mp (hs' hz).1.le, (hs' hz).2.le,hH⟩

lemma mz_im' (γ : Mob) (z : ℂ) :
    (mz γ z).im = z.im / normSq (md γ z) := by simp [mz_im]

lemma denom_sq (γ : Mob) (z : ℂ) :
    normSq (md γ z) =
      ((γ 1 0 : ℝ) * z.re + γ 1 1)^2 + (γ 1 0 : ℝ)^2 * z.im^2 := by
  simp [normSq_apply, md]
  ring

variable {γ : Mob}

lemma action_bound (hz : 0 < z.im) (γ : Mob) :
    (mz γ z).im * z.im * (γ 1 0 : ℝ)^2 ≤ 1 := by
  rw [mz_im', mul_assoc, div_mul_eq_mul_div, div_le_iff₀
    (normSq_pos.mpr (md_ne (det_pos _) hz)), one_mul, denom_sq]
  nlinarith [sq_nonneg ((γ 1 0 : ℝ) * z.re + γ 1 1)]

lemma upper (hc : γ 1 0 = 0) :
    γ 0 0 = 1 ∧ γ 1 1 = 1 ∨ γ 0 0 = -1 ∧ γ 1 1 = -1 := by
  apply Int.mul_eq_one_iff_eq_one_or_neg_one.mp
  simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using γ.prop

lemma mz_upper (hc : γ 1 0 = 0) (z : ℂ) :
    mz γ z = z + ↑(γ 0 0 * γ 0 1) := by
  rcases upper hc with ⟨ha,hd⟩ | ⟨ha,hd⟩ <;> simp [mz, md, ha, hd, hc]
  ring

lemma height (hz : 0 < z.im) (γ : Mob) : (mz γ z).im ≤ max z.im z.im⁻¹ := by
  by_cases hc : γ 1 0 = 0
  · apply le_max_of_le_left
    simp [mz_upper hc]
  apply le_max_of_le_right
  rw [← one_div, le_div_iff₀ hz]
  have h1 : 1 ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  calc
    _ ≤ (mz γ z).im * z.im * (γ 1 0 : ℝ)^2 :=
      le_mul_of_one_le_right (mul_nonneg (mz_pos (det_pos γ) hz).le hz.le)
        (by rw [← sq_abs]; exact one_le_pow₀ h1)
    _ ≤ _ := action_bound hz γ

lemma c_bound (hz : z ∈ wide) (hg : mz γ z ∈ wide) : |γ 1 0| ≤ 1 := by
  suffices |γ 1 0| < 2 by omega
  by_contra! hh
  have hh : 2 ≤ |(γ 1 0 : ℝ)| := by exact_mod_cast hh
  have h : (3/4) * (3/4) * 2^2 ≤ (mz γ z).im * z.im * |(γ 1 0 : ℝ)|^2 := by
    have := pos hz
    have := pos hg
    gcongr
    · exact hg.2.le
    · exact hz.2.le
  rw [sq_abs] at h
  linarith [action_bound (pos hz) γ]

lemma d_bound (hz : z ∈ wide) (hg : mz γ z ∈ wide) : |γ 1 1| ≤ 1 := by
  by_cases hc : γ 1 0 = 0
  · rcases upper hc with h|h <;> simp [h.2]
  have h := hg.2
  rw [mz_im', lt_div_iff₀ (normSq_pos.mpr (md_ne (det_pos _) (pos hz))), denom_sq] at h
  have hc' : |(γ 1 0 : ℝ)| = 1 := by
    exact_mod_cast (c_bound hz hg).antisymm (Int.one_le_abs hc)
  rw [← sq_abs (γ 1 0 : ℝ), hc'] at h
  have h1 : |(γ 1 0 : ℝ) * z.re + γ 1 1| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sq_nonneg (z.im - 2/3)]
  have h2 : |(γ 1 0 : ℝ) * z.re| < 3/4 := by
    rw [abs_mul, hc', one_mul]
    exact hz.1
  suffices |γ 1 1| < 2 by omega
  have : |(γ 1 1 : ℝ)| < 2 := by
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  exact_mod_cast this

lemma a_bound (hz : z ∈ wide) (hg : mz γ z ∈ wide) : |γ 0 0| ≤ 1 := by
  have h := d_bound (γ := γ⁻¹) hg (by rwa [mz_inv_mz γ (pos hz)])
  simpa [Matrix.adjugate_fin_two] using h

lemma b_bound (hz : z ∈ wide) (hg : mz γ z ∈ wide) : |γ 0 1| ≤ 2 := by
  by_cases hc : γ 1 0 = 0
  · have h := hg.1
    rw [mz_upper hc, add_re, intCast_re] at h
    suffices |γ 0 0 * γ 0 1| ≤ 2 by
      rcases upper hc with h|h <;> simpa [h.1] using this
    have : |((γ 0 0 * γ 0 1 : ℤ) : ℝ)| ≤ 2 := by
      rw [abs_lt] at h
      rw [abs_le]
      constructor <;> linarith [(abs_lt.mp hz.1)]
    exact_mod_cast this
  · have det := γ.prop
    rw [Matrix.det_fin_two] at det
    calc
      _ ≤ |γ 0 1 * γ 1 0| := by
        rw [abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hc)
      _ = |γ 0 0 * γ 1 1 - 1| := by congr 1; omega
      _ ≤ |γ 0 0 * γ 1 1| + |(1:ℤ)| := abs_sub _ _
      _ ≤ 1 * 1 + 1 := by
        rw [abs_mul, abs_one]
        gcongr
        · exact a_bound hz hg
        · exact d_bound hz hg
      _ ≤ _ := by decide

lemma bounded (hz : z ∈ wide) (hg : mz γ z ∈ wide) (i j) : |γ i j| ≤ 2 := by
  fin_cases i <;> fin_cases j
  · exact le_trans (a_bound hz hg) (by decide)
  · exact b_bound hz hg
  · exact le_trans (c_bound hz hg) (by decide)
  · exact le_trans (d_bound hz hg) (by decide)

variable {D : ℕ}

lemma eq_of_entry_sub_lt {δ : Mob}
    (he : incl D (red D γ) = incl D (red D δ))
    (hlt : ∀ i j, |γ i j - δ i j| < D) : γ = δ := by
  ext i j
  apply sub_eq_zero.mp ∘ abs_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) (hlt i j)
  rw [dvd_abs, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simpa using congrArg (fun m : Label D => m.val i j) he

lemma overlap_finite : Set.Finite {γ : Mob | ∃ z, z ∈ wide ∧ mz γ z ∈ wide} := by
  refine .of_injOn (f := fun γ => incl 5 (red 5 γ)) (fun _ _ => mem_univ _) ?_ (finite_univ)
  rintro γ ⟨z,hz,hg⟩ δ ⟨w,hw,hd⟩ he
  apply eq_of_entry_sub_lt he
  exact fun i j => lt_of_le_of_lt (abs_sub _ _)
    (lt_of_le_of_lt (add_le_add (bounded hz hg i j) (bounded hw hd i j)) (by decide))

lemma unique (hD : 4 ≤ D) {M : Label D} (hz : z ∈ wide)
    (hg : mz γ z ∈ wide) (he : tag γ M = M) : γ = 1 := by
  apply eq_of_entry_sub_lt (D := D)
  · simpa [tag] using he
  · intro i j
    have hi : |(1 : Mob) i j| ≤ 1 := by simp [Matrix.one_apply]; split <;> simp
    exact lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt (add_le_add (bounded hz hg i j) hi)
      (by omega))

lemma free (hD : 4 ≤ D) {M : Label D} (hz : 0 < z.im)
    (hg : mz γ z = z) (he : tag γ M = M) : γ = 1 := by
  obtain ⟨δ,hδ⟩ := cover hz
  have h1 : δ * γ * δ⁻¹ = 1 := by
    refine unique hD (M := tag δ M) (sub hδ) ?_ ?_
    · rw [Matrix.SpecialLinearGroup.coe_mul, mz_mul _ (det_pos _) (pos (sub hδ)),
        mz_inv_mz _ hz, Matrix.SpecialLinearGroup.coe_mul, mz_mul _ (det_pos _) hz, hg]
      exact sub hδ
    · rw [← tag_mul, inv_mul_cancel_right, tag_mul, he]
  simpa [mul_inv_eq_one] using h1

lemma locally_finite (hz : 0 < z.im) : ∃ S : Finset Mob,
    ∀ᶠ w in 𝓝 z, ∀ γ : Mob, mz γ w ∈ wide → γ ∈ S := by
  classical
  obtain ⟨δ,hδ⟩ := cover hz
  use overlap_finite.toFinset.image (· * δ)
  filter_upwards [((mz_analytic (det_pos δ) hz).continuousAt
    (wide_open.mem_nhds (sub hδ))), continuous_im.continuousAt (lt_mem_nhds hz)]
    with w (hw : mz δ w ∈ wide) (hw' : 0 < w.im)
  intro γ hg
  refine Finset.mem_image.mpr ⟨γ * δ⁻¹, overlap_finite.mem_toFinset.mpr ?_, by simp⟩
  refine ⟨_, hw, ?_⟩
  rwa [Matrix.SpecialLinearGroup.coe_mul, mz_mul _ (det_pos _) (pos hw), mz_inv_mz _ hw']

open scoped ComplexConjugate

def roof (z : ℂ) :=
  Real.smoothTransition (4 - 9*z.re^2) * Real.smoothTransition (32*z.im - 25)

lemma roof_nonneg (z) : 0 ≤ roof z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma roof_smooth : ContDiff ℝ ∞ roof := by
  unfold roof
  simp only [← reCLM_apply, ← imCLM_apply]
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma roof_supp : tsupport roof ⊆ wide := by
  apply subset_trans (b := {z | 0 ≤ 4 - 9*z.re^2} ∩ {z | 0 ≤ 32*z.im - 25})
  · apply closure_minimal _ ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le continuous_const (by fun_prop)))
    intro z hz
    change roof z ≠ 0 at hz
    constructor
    · exact le_of_not_gt fun h =>
        hz (by rw [roof, Real.smoothTransition.zero_of_nonpos h.le, zero_mul])
    · exact le_of_not_gt fun (h : 32*z.im - 25 < 0) =>
        hz (by rw [roof, Real.smoothTransition.zero_of_nonpos h.le, mul_zero])
  · rintro z ⟨h,h'⟩
    simp only [_root_.Set.mem_ofPred] at *
    constructor
    · rw [abs_lt]
      constructor <;> nlinarith
    · linarith

lemma roof_reflect (z) : roof (-conj z) = roof z := by simp [roof]

lemma roof_eq (hz : z ∈ narrow) : ∀ᶠ w in 𝓝 z, roof w = 1 := by
  have h1 : 1 < 4 - 9*z.re^2 := by
    obtain ⟨h,h'⟩ := abs_le.mp hz.1
    nlinarith
  have h2 : 1 < 32*z.im - 25 := by linarith [hz.2]
  have f : Continuous (fun w : ℂ => 4 - 9*w.re^2) := by fun_prop
  have g : Continuous (fun w : ℂ => 32*w.im - 25) := by fun_prop
  filter_upwards [f.continuousAt (lt_mem_nhds h1), g.continuousAt (lt_mem_nhds h2)]
    with w (h : 1 < 4 - 9*w.re^2) (h' : 1 < 32*w.im - 25)
  rw [roof, Real.smoothTransition.one_of_one_le h.le,
      Real.smoothTransition.one_of_one_le h'.le, mul_one]

def ray (z : ℂ) := ∑' γ : Mob, roof (mz γ z)

lemma ray_local (hz : 0 < z.im) : ∃ S : Finset Mob, ∀ᶠ w in 𝓝 z,
    HasSum (fun γ : Mob => roof (mz γ w)) (∑ γ ∈ S, roof (mz γ w)) := by
  obtain ⟨S,h⟩ := locally_finite hz
  use S
  filter_upwards [h] with w hw
  refine hasSum_sum_of_ne_finset_zero fun γ hγ => ?_
  exact image_eq_zero_of_notMem_tsupport (mt (fun h => hw γ (roof_supp h)) hγ)

lemma ray_smooth (hz : 0 < z.im) : ContDiffAt ℝ ∞ ray z := by
  obtain ⟨S,h⟩ := ray_local hz
  refine (ContDiffAt.sum (s := S) (fun γ _ => roof_smooth.contDiffAt.comp z
    ((mz_analytic (det_pos γ) hz).contDiffAt.restrict_scalars ℝ))).congr_of_eventuallyEq ?_
  exact h.mono fun _ hw => hw.tsum_eq

lemma ray_sum (hz : 0 < z.im) : HasSum (fun γ : Mob => roof (mz γ z)) (ray z) := by
  obtain ⟨S,h⟩ := ray_local hz
  exact h.self_of_nhds.summable.hasSum

lemma ray_pos (hz : 0 < z.im) : 0 < ray z := by
  obtain ⟨δ,hδ⟩ := cover hz
  calc
    _ < roof (mz δ z) := by rw [(roof_eq hδ).self_of_nhds]; norm_num
    _ ≤ _ := (ray_sum hz).summable.le_tsum δ fun _ _ => roof_nonneg _

lemma ray_mz (hz : 0 < z.im) (δ : Mob) : ray (mz δ z) = ray z := by
  simpa [ray, mz_mul _ (det_pos δ) hz] using
    (Equiv.mulRight δ).tsum_eq (fun γ => roof (mz γ z))

def mirror (γ : Mob) : Mob :=
  ⟨!![γ 0 0,-γ 0 1;-γ 1 0,γ 1 1], by
    simp [Matrix.det_fin_two]
    exact (Matrix.det_fin_two _).symm.trans γ.prop⟩

lemma mirror_invol : Involutive mirror := by
  intro γ
  ext i j; fin_cases i <;> fin_cases j <;> simp [mirror]

lemma mz_mirror (γ : Mob) (z : ℂ) :
    mz (mirror γ) (-conj z) = -conj (mz γ z) := by
  simp [mz, md, mirror]
  ring

lemma ray_reflect (z) : ray (-conj z) = ray z := by
  have e := mirror_invol.toPerm.tsum_eq (fun γ => roof (mz γ (-conj z)))
  refine e.symm.trans ?_
  exact tsum_congr fun γ => by
    change roof (mz (mirror γ) _) = _
    rw [mz_mirror, roof_reflect]

variable (H : ℝ)

def screen (z : ℂ) :=
  (roof z / ray z) * Real.smoothTransition (H+1 - z.im)

lemma screen_supp : tsupport (screen H) ⊆ wide := by
  apply subset_trans _ roof_supp
  exact tsupport_mul_subset_left.trans (by simp only [div_eq_mul_inv]; exact tsupport_mul_subset_left)

lemma screen_compact : HasCompactSupport (screen H) := by
  suffices tsupport (screen H) ⊆ {z | z.im ≤ H+1} by
    simpa only [HasCompactSupport, inter_eq_left.mpr this] using
      compact (isClosed_tsupport _) (screen_supp H) (H+1)
  apply closure_minimal _ (isClosed_le continuous_im continuous_const)
  exact fun z hz => le_of_not_gt fun h =>
    hz (by rw [screen, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), mul_zero])

lemma screen_nonneg (z) : 0 ≤ screen H z := by
  exact mul_nonneg (div_nonneg (roof_nonneg _) (tsum_nonneg fun _ => roof_nonneg _))
    (Real.smoothTransition.nonneg _)

lemma screen_smooth : ContDiff ℝ ∞ (screen H) := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases h : z ∈ tsupport (screen H)
  · have hz := pos (screen_supp H h)
    refine ContDiffAt.mul (roof_smooth.contDiffAt.div (ray_smooth hz) (ray_pos hz).ne') ?_
    simp only [← imCLM_apply]
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

lemma screen_reflect (z) : screen H (-conj z) = screen H z := by
  simp [screen, roof_reflect, ray_reflect]

lemma screen_sum (hz : 0 < z.im) (hH : ∀ γ : Mob, (mz γ z).im ≤ H) :
    HasSum (fun γ : Mob => screen H (mz γ z)) 1 := by
  have h := (ray_sum hz).div_const (ray z)
  rw [div_self (ray_pos hz).ne'] at h
  convert! h using 1
  funext γ
  rw [screen, Real.smoothTransition.one_of_one_le (x := H+1 - (mz γ z).im) (by linarith [hH γ]),
    mul_one, ray_mz hz]

end Sector

/-! Fiber cutoff -/

namespace Screen

open MeasureTheory

def window (x : ℝ) := Real.smoothTransition (x + 1) - Real.smoothTransition x

lemma window_smooth : ContDiff ℝ ∞ window :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).sub Real.smoothTransition.contDiff

lemma window_nonneg (x) : 0 ≤ window x := by
  unfold window
  rcases le_total x 0 with h|h
  · rw [Real.smoothTransition.zero_of_nonpos h, sub_zero]
    exact Real.smoothTransition.nonneg _
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1)]
    exact sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma window_zero {x} (hx : 1 ≤ |x|) : window x = 0 := by
  unfold window
  rcases le_abs.mp hx with h|h
  · rw [Real.smoothTransition.one_of_one_le h,
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+1), sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : x+1 ≤ 0), sub_self]

lemma split {x} (hx : x ∈ Icc (0:ℝ) 1) : window (x-1) + window x = 1 := by
  unfold window
  rw [sub_add_cancel, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.2),
    Real.smoothTransition.one_of_one_le (by linarith [hx.1] : 1 ≤ x+1)]
  ring

open intervalIntegral in
lemma integral_window : ∫ x, window x = 1 := by
  have h := window_smooth.continuous
  calc
    _ = ∫ x in (-1:ℝ)..1, window x := by
      rw [integral_of_le (by norm_num)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => window_zero ?_).symm
      by_contra! hh
      exact hx ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩
    _ = ∫ x in (0:ℝ)..1, window (x-1) + window x := by
      rw [intervalIntegral.integral_add
            ((show Continuous (fun x => window (x-1)) by fun_prop).intervalIntegrable ..)
            (h.intervalIntegrable ..), integral_comp_sub_right, sub_self, zero_sub,
          integral_add_adjacent_intervals (h.intervalIntegrable ..) (h.intervalIntegrable ..)]
    _ = ∫ _ in (0:ℝ)..1, (1:ℝ) := intervalIntegral.integral_congr fun _ hx => split (by simpa using hx)
    _ = _ := by simp

lemma interval_sum (x : ℝ) : ∃ S : Finset ℤ,
    (∑ n ∈ S, window (x+n) = 1) ∧ ∀ n : ℤ, n ∉ S → window (x+n) = 0 := by
  let m := -⌊x⌋
  have h1 : 0 ≤ x + m := by simpa [m] using Int.floor_le x
  have h2 : x + m ≤ 1 := by simp [m]; linarith [Int.lt_floor_add_one x]
  refine ⟨{m-1,m}, ?_, ?_⟩
  · simpa [← add_sub_assoc] using (split ⟨h1,h2⟩)
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases show n ≤ m - 2 ∨ m + 1 ≤ n by omega with he|he
    · have : (n:ℝ) ≤ m - 2 := by exact_mod_cast he
      exact window_zero (le_abs.mpr (.inr (by linarith)))
    · have : (m:ℝ) + 1 ≤ n := by exact_mod_cast he
      exact window_zero (le_abs.mpr (.inl (by linarith)))

variable {t : ℕ}

lemma box_sum (x : Fin t → ℝ) :
    HasSum (fun n : Fin t → ℤ => ∏ i, window (x i + n i)) 1 := by
  choose S h h' using fun i => interval_sum (x i)
  have e := Finset.prod_univ_sum S (fun i n => window (x i+n))
  simp only [h, Finset.prod_const_one] at e
  rw [e]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  simp [Fintype.mem_piFinset] at hn
  obtain ⟨i,hi⟩ := hn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h' i _ hi)

def row (x : Fin t → ℝ) := ∏ i, window (x i)
def fn (v : Fiber t) := row v.1 * row v.2

lemma row_nonneg (x : Fin t → ℝ) : 0 ≤ row x := Finset.prod_nonneg fun _ _ => window_nonneg _
lemma nonneg (v : Fiber t) : 0 ≤ fn v := mul_nonneg (row_nonneg _) (row_nonneg _)

lemma smooth : ContDiff ℝ ∞ (fn (t := t)) := by
  unfold fn row
  have := window_smooth
  fun_prop

private lemma pair {A B : Type} {f : A → ℝ} {g : B → ℝ}
    (hf : HasSum f 1) (hg : HasSum g 1) : HasSum (fun p : A × B => f p.1 * g p.2) (1*1) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

lemma sum (v : Fiber t) : HasSum (fun n => fn (v + latt n)) 1 := by
  rw [← one_mul (1:ℝ)]
  simpa only [fn, row, Prod.fst_add, Prod.snd_add, Pi.add_apply, latt_fst, latt_snd] using
    pair (box_sum v.1) (box_sum v.2)

lemma integral_row : ∫ x : Fin t → ℝ, row x = 1 := by
  unfold row
  rw [integral_fintype_prod_volume_eq_pow, integral_window, one_pow]

lemma integral_fn : ∫ x : Fiber t, fn x = 1 := by
  unfold fn
  rw [MeasureTheory.Measure.volume_eq_prod, integral_prod_mul, integral_row, one_mul]

lemma box_mem {v : Fiber t} (h : fn v ≠ 0) : v ∈ closedBall 0 1 := by
  have hrow (x : Fin t → ℝ) (hx : row x ≠ 0) : ‖x‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_contra! h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (window_zero h.le))
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
  exact max_le (hrow _ h1) (hrow _ h2)

lemma compact : HasCompactSupport (fn (t := t)) :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ => box_mem) isClosed_closedBall)

lemma covered (v : Fiber t) : ∃ n, v + latt n ∈ closedBall 0 1 := by
  by_contra! h
  have e (n) : fn (v + latt n) = 0 := not_ne_iff.mp (mt box_mem (h n))
  have := (sum v).tsum_eq
  simp [e] at this

end Screen
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
