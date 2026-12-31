module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.FinCases

/-!
Square radial coordinates in the plane. `axis i` is the outward normal of
side `i : Face`. `dir (i, θ)` parametrizes that side for `θ ∈ [-1,1]`.
`arc` consists of these parameters; `arcOpen` drops endpoints. `D z` is
the max norm.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands.Square

open Complex (I)
open Set
open scoped ComplexConjugate RealInnerProductSpace

abbrev Face := Fin 4
abbrev Angle := Face × ℝ

def arc : Set Angle := univ ×ˢ Icc (-1) 1
def arcOpen : Set Angle := univ ×ˢ Ioo (-1) 1

lemma mem_arc {a : Angle} : a ∈ arc ↔ |a.2| ≤ 1 :=
  ⟨fun h ↦ abs_le.mpr h.2, fun h ↦ ⟨trivial, abs_le.mp h⟩⟩

lemma mem_arcOpen {a : Angle} : a ∈ arcOpen ↔ |a.2| < 1 :=
  ⟨fun h ↦ abs_lt.mpr h.2, fun h ↦ ⟨trivial, abs_lt.mp h⟩⟩

lemma arcOpen_subset_arc : arcOpen ⊆ arc :=
  fun _ h ↦ mem_arc.mpr (mem_arcOpen.mp h).le

lemma isCompact_arc : IsCompact arc := isCompact_univ.prod isCompact_Icc
lemma isOpen_arcOpen : IsOpen arcOpen := isOpen_univ.prod isOpen_Ioo

def axis (i : Face) : ℂ := I ^ i.val

def proj (i : Face) (z : ℂ) : ℝ := ⟪axis i, z⟫

def D (z : ℂ) : ℝ := max |z.re| |z.im|

@[simp] lemma axis_zero : axis 0 = 1 := pow_zero _
@[simp] lemma axis_one : axis 1 = I := pow_one _
@[simp] lemma axis_two : axis 2 = -1 := Complex.I_sq
@[simp] lemma axis_three : axis 3 = -I := by
  change I ^ 3 = _
  rw [pow_succ, Complex.I_sq, neg_one_mul]

@[simp] lemma norm_axis (i : Face) : ‖axis i‖ = 1 := by
  rw [axis, norm_pow, Complex.norm_I, one_pow]

lemma axis_add_one (i : Face) : axis (i + 1) = axis i * I := by
  fin_cases i <;> simp

lemma conj_axis_mul (i : Face) : conj (axis i) * axis i = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_axis, one_pow, Complex.ofReal_one]

/-- Rotation taking the right-hand face to face `i`. -/
def rot (i : Face) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := axis i * z
  invFun z := conj (axis i) * z
  left_inv z := by dsimp only; rw [← mul_assoc, conj_axis_mul, one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc, mul_comm (axis i), conj_axis_mul, one_mul]
  map_add' _ _ := mul_add ..
  map_smul' c z := mul_smul_comm c (axis i) z
  norm_map' z := by change ‖axis i * z‖ = _; rw [norm_mul, norm_axis, one_mul]

def dir (a : Angle) : ℂ := rot a.1 ⟨1, a.2⟩

variable (i : Face) (z : ℂ)

lemma rot_apply : rot i z = axis i * z := rfl
lemma rot_symm_apply : (rot i).symm z = conj (axis i) * z := rfl

lemma re_rot_symm : ((rot i).symm z).re = proj i z := by
  rw [proj, Complex.inner, rot_symm_apply, mul_comm]

lemma im_rot_symm : ((rot i).symm z).im = proj (i+1) z := by
  rw [proj, Complex.inner, axis_add_one, map_mul, Complex.conj_I, ← mul_assoc,
    mul_comm z, ← rot_symm_apply]
  simp

@[simp] lemma proj_rot : proj i (rot i z) = z.re := by rw [← re_rot_symm]; simp

lemma proj_next_rot : proj (i+1) (rot i z) = z.im := by rw [← im_rot_symm]; simp

@[simp] lemma proj_zero : proj 0 z = z.re := by simp [proj, Complex.inner]
@[simp] lemma proj_one : proj 1 z = z.im := by simp [proj, Complex.inner]
@[simp] lemma proj_two : proj 2 z = -z.re := by simp [proj, Complex.inner]
@[simp] lemma proj_three : proj 3 z = -z.im := by simp [proj, Complex.inner]

lemma proj_smul (r : ℝ) : proj i (r • z) = r * proj i z := inner_smul_right ..

lemma abs_re_le : |z.re| ≤ D z := le_max_left ..
lemma abs_im_le : |z.im| ≤ D z := le_max_right ..
lemma D_nonneg : 0 ≤ D z := (abs_nonneg _).trans (abs_re_le z)
@[simp] lemma D_zero : D 0 = 0 := by simp [D]
lemma D_le_norm : D z ≤ ‖z‖ := max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

lemma norm_le : ‖z‖ ≤ 2 * D z := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add (abs_re_le _) (abs_im_le _))

lemma D_pos {z : ℂ} (hz : z ≠ 0) : 0 < D z :=
  pos_of_mul_pos_right ((norm_pos_iff.mpr hz).trans_le (norm_le _)) (by norm_num)

@[simp] lemma D_rot : D (rot i z) = D z := by
  fin_cases i <;> simp [D, rot_apply, max_comm]

@[simp] lemma D_rot_symm : D ((rot i).symm z) = D z := by rw [← D_rot i]; simp

lemma D_eq_max : D z = max |proj i z| |proj (i+1) z| := by
  rw [← re_rot_symm, ← im_rot_symm]
  exact (D_rot_symm i z).symm

lemma abs_proj_le : |proj i z| ≤ D z := by rw [D_eq_max i]; exact le_max_left ..
lemma proj_le_D : proj i z ≤ D z := (le_abs_self _).trans (abs_proj_le _ _)

lemma exists_proj_eq_D : ∃ i, proj i z = D z := by
  rcases max_choice |z.re| |z.im| with h | h <;> rw [D, h]
  · rcases abs_choice z.re with e | e
    · exact ⟨0, (proj_zero z).trans e.symm⟩
    · exact ⟨2, (proj_two z).trans e.symm⟩
  · rcases abs_choice z.im with e | e
    · exact ⟨1, (proj_one z).trans e.symm⟩
    · exact ⟨3, (proj_three z).trans e.symm⟩

lemma D_smul (r : ℝ) : D (r • z) = |r| * D z := by
  rw [D_eq_max 0, proj_smul, proj_smul, D_eq_max 0, abs_mul, abs_mul,
    mul_max_of_nonneg _ _ (abs_nonneg r)]

lemma D_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) : D (r • z) = r * D z := by
  rw [D_smul, abs_of_nonneg hr]

@[fun_prop] lemma continuous_D : Continuous D :=
  Complex.continuous_re.abs.max Complex.continuous_im.abs

@[fun_prop] lemma continuous_proj : Continuous (proj i) := by
  simp_rw [show proj i = (fun z ↦ ((rot i).symm z).re) from funext fun _ ↦ (re_rot_symm ..).symm]
  exact Complex.continuous_re.comp (rot i).symm.continuous

lemma dir_eq (t : ℝ) : dir (i,t) = axis i + t • axis (i+1) := by
  rw [axis_add_one, ← mul_smul_comm]
  change axis i * ⟨1,t⟩ = _
  rw [show (⟨1,t⟩ : ℂ) = 1 + t • I by apply Complex.ext <;> simp, mul_add, mul_one]

@[fun_prop] lemma continuous_dir : Continuous dir := by
  have : dir = fun a ↦ axis a.1 + a.2 • axis (a.1+1) := funext fun a ↦ dir_eq a.1 a.2
  rw [this]
  have h1 : Continuous axis := continuous_of_discreteTopology
  have h2 : Continuous (fun i ↦ axis (i+1)) := continuous_of_discreteTopology
  exact (h1.comp continuous_fst).add (continuous_snd.smul (h2.comp continuous_fst))

lemma proj_dir (a : Angle) : proj a.1 (dir a) = 1 := proj_rot _ _
lemma proj_next_dir (a : Angle) : proj (a.1+1) (dir a) = a.2 := proj_next_rot _ _

lemma D_dir {a : Angle} (ha : a ∈ arc) : D (dir a) = 1 := by
  rw [D_eq_max a.1, proj_dir, proj_next_dir, abs_one, max_eq_left (mem_arc.mp ha)]

lemma norm_dir_sq (a : Angle) : ‖dir a‖^2 = 1 + a.2^2 := by
  rw [dir, LinearIsometryEquiv.norm_map, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

lemma proj_add_two : proj (i+1+1) z = -proj i z := by
  rw [proj, axis_add_one, axis_add_one, mul_assoc, Complex.I_mul_I, mul_neg_one, inner_neg_left]
  rfl

lemma proj_dir_lt {a : Angle} (ha : a ∈ arcOpen) (hi : i ≠ a.1) : proj i (dir a) < 1 := by
  have ha' := mem_arcOpen.mp ha
  have cases : ∀ i j : Face, i ≠ j → i = j+1 ∨ i = j+1+1 ∨ i = j+1+1+1 := by decide
  rcases cases i a.1 hi with rfl|rfl|rfl
  · rw [proj_next_dir]; exact (le_abs_self _).trans_lt ha'
  · rw [proj_add_two, proj_dir]; norm_num
  · rw [proj_add_two, proj_next_dir]; exact (neg_le_abs _).trans_lt ha'

lemma exists_smul_dir : ∃ a ∈ arc, D z • dir a = z := by
  by_cases hz : z = 0
  · exact ⟨(0,0), mem_arc.mpr (by simp), by simp [hz]⟩
  obtain ⟨i, h⟩ := exists_proj_eq_D z
  refine ⟨(i, proj (i+1) z / D z), mem_arc.mpr ?_, ?_⟩
  · dsimp only
    rw [abs_div, abs_of_pos (D_pos hz), div_le_one (D_pos hz)]
    exact abs_proj_le ..
  · apply (rot i).symm.injective
    rw [map_smul]
    simp only [dir, LinearIsometryEquiv.symm_apply_apply]
    apply Complex.ext
    · rw [re_rot_symm, Complex.smul_re, smul_eq_mul, h, mul_one]
    · rw [im_rot_symm, Complex.smul_im, smul_eq_mul]
      exact mul_div_cancel₀ _ (D_pos hz).ne'

/-- Ray evaluation on square coordinates. -/
def ray (p : Angle × ℝ) : ℂ := p.2 • dir p.1

@[fun_prop] lemma continuous_ray : Continuous ray :=
  continuous_snd.smul (continuous_dir.comp continuous_fst)

lemma D_ray {a : Angle} (ha : a ∈ arc) {r : ℝ} (hr : 0 ≤ r) : D (ray (a,r)) = r := by
  simp only [ray, D_smul_of_nonneg _ hr, D_dir ha, mul_one]

lemma injOn_ray : InjOn ray (arcOpen ×ˢ Ioi (0 : ℝ)) := by
  rintro ⟨a,r⟩ ⟨ha, hr⟩ ⟨b,r'⟩ ⟨hb, hr'⟩ e
  change 0 < r at hr
  change 0 < r' at hr'
  change a ∈ arcOpen at ha
  change b ∈ arcOpen at hb
  obtain rfl : r = r' := by
    have := congrArg D e
    rwa [D_ray (arcOpen_subset_arc ha) hr.le, D_ray (arcOpen_subset_arc hb) hr'.le] at this
  have e' : dir a = dir b := smul_right_injective _ hr.ne' e
  have h : a.1 = b.1 := by
    by_contra hn
    have := proj_dir_lt _ hb hn
    rw [← e', proj_dir] at this
    exact lt_irrefl _ this
  have h' : a.2 = b.2 := by rw [← proj_next_dir a, e', h, proj_next_dir]
  exact Prod.ext (Prod.ext h h') rfl

end OAI.Analysis.Langlands.Square
