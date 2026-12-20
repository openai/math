module
public import OAI.NumberTheory.BSD.C09.Wave.Def
public import OAI.NumberTheory.BSD.C09.Wave.Profile
import OAI.NumberTheory.BSD.C12.QBasis

@[expose] public section
noncomputable section

open Set
open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.WaveSum

/-- Angular numerator of a wave of mixed degree `q`. -/
def harm (q g : ℍ) : ℝ := 8 * ‖q‖ + 4 * ⟪g, q⟫

section
variable (q g : ℍ) (u : UQuat)

@[simp] theorem harm_zero : harm 0 g = 0 := by simp [harm]

@[fun_prop]
theorem continuous_harm {X : Type*} [TopologicalSpace X] {q g : X → ℍ}
    (hq : Continuous q) (hg : Continuous g) :
    Continuous (fun x => harm (q x) (g x)) := by
  unfold harm; fun_prop

theorem harm_smul {a : ℝ} (ha : 0 ≤ a) : harm (a • q) g = a * harm q g := by
  rw [harm, harm, norm_smul, Real.norm_of_nonneg ha, real_inner_smul_right]
  ring

theorem le_harm : 4 * ‖q‖ ≤ harm q u := by
  have h := (abs_le.mp (abs_real_inner_le_norm (u : ℍ) q)).1
  rw [u.norm_coe] at h
  unfold harm; linarith

theorem harm_le : harm q u ≤ 12 * ‖q‖ := by
  have h := real_inner_le_norm (u : ℍ) q
  rw [u.norm_coe] at h
  unfold harm; linarith

theorem harm_nonneg : 0 ≤ harm q u := (le_harm q u).trans' (by positivity)

theorem harm_pos {q : ℍ} (hne : q ≠ 0) (u : UQuat) : 0 < harm q u :=
  lt_of_lt_of_le (by positivity) (le_harm q u)

theorem harm_star : harm q (star g) = harm (star q) g := by
  rw [harm, harm, norm_star, Quaternion.inner_def, Quaternion.inner_def, star_star,
    ← star_mul, Quaternion.re_star, qre_mul_comm]

theorem harm_mul_right : harm q (g * u) = harm (q * star (u : ℍ)) g := by
  rw [harm, harm, norm_mul, norm_star, UQuat.norm_coe, mul_one, qinner_mul_right]

theorem harm_mul_left : harm q ((u : ℍ) * g) = harm (star (u : ℍ) * q) g := by
  rw [harm, harm, norm_mul, norm_star, UQuat.norm_coe, one_mul, qinner_mul_left]

theorem harm_mul_inv_right :
    harm q (g * (u : ℍ)⁻¹) = harm (q * u) g := by
  rw [← UQuat.coe_inv, harm_mul_right, UQuat.coe_inv, u.inv_eq_star, star_star]

theorem harm_mul_inv_left :
    harm q ((u : ℍ)⁻¹ * g) = harm ((u : ℍ) * q) g := by
  rw [← UQuat.coe_inv, harm_mul_left, UQuat.coe_inv, u.inv_eq_star, star_star]

end

variable (G : PhaseGroup)

section strip
variable (q : ℍ) (a b : ℝ)

/-- Unnormalized strip (arbitrary endpoints). -/
def strip : Profile G :=
  (Profile.box (Z.t ⁻¹' Ioo a b) 1).mulCont
    (fun z => harm q z.g / z.rho)
    ((by fun_prop : Continuous (fun z : Z G => harm q z.g)).div Z.continuous_rho Z.rho_ne)
    (fun z => div_nonneg (harm_nonneg ..) z.rho_nonneg)

theorem lsc_strip : (strip G q a b).Lsc := by
  have hh : Continuous (fun z : Z G => harm q z.g / z.rho) :=
    Continuous.div (by fun_prop) Z.continuous_rho Z.rho_ne
  have hopen : IsOpen ((Z.t : Z G → ℝ) ⁻¹' Ioo a b) :=
    isOpen_Ioo.preimage Z.continuous_t
  exact Profile.lowerSemicontinuous_mul hh.lowerSemicontinuous (Profile.lsc_box 1 hopen)
    (fun z => div_nonneg (harm_nonneg ..) z.rho_nonneg) (Profile.nonneg _)

variable {G} (z : Z G)

theorem strip_apply : strip G q a b z =
    if z.t ∈ Ioo a b then harm q z.g / z.rho else 0 := by
  have hopen : IsOpen ((Z.t : Z G → ℝ) ⁻¹' Ioo a b) :=
    isOpen_Ioo.preimage Z.continuous_t
  have hb : Bornology.IsBounded ((Z.t : Z G → ℝ) ⁻¹' Ioo a b) :=
    (Z.isCompact_preimage_t isCompact_Icc).isBounded.subset
      (preimage_mono Ioo_subset_Icc_self)
  change _ * Profile.box _ _ z = _
  rw [Profile.box_apply _ _ hopen.measurableSet hb]
  by_cases h : z.t ∈ Ioo a b <;> simp [h]

variable (G)

@[simp] theorem strip_zero : strip G 0 a b = 0 := by
  ext; simp [strip_apply]

theorem strip_short (h : b ≤ a) : strip G q a b = 0 := by
  ext; simp [strip_apply, h]

theorem smul_strip (r : ℝ) :
    r • strip G q a b = strip G (max r 0 • q) a b := by
  ext
  rw [Profile.smul_apply, strip_apply, strip_apply, harm_smul _ _ (le_max_right ..)]
  split
  · rw [mul_div_assoc]
  · rw [mul_zero]

theorem strip_smul {r : ℝ} (hr : 0 ≤ r) :
    strip G (r • q) a b = r • strip G q a b := by rw [smul_strip, max_eq_left hr]

theorem star_strip :
    star (strip G q a b) = strip G (star q) (-b) (-a) := by
  ext z
  simp only [Profile.star_apply, strip_apply, Z.t_inv, Z.g_inv,
    show (-z.t ∈ Ioo a b) = (z.t ∈ Ioo (-b) (-a)) by
      simp only [mem_Ioo]; grind]
  split
  · change _ * (harm q (z.g : ℍ)⁻¹ / _) = _
    rw [UQuat.inv_eq_star, harm_star, Z.freq_inv, Z.rho_inv, ← z.rho_sq]
    field_simp [z.rho_ne]
  · rw [mul_zero]

variable {G}

theorem tr_strip :
    (strip G q a b).tr z = strip G (q * z.mark) (a + z.t) (b + z.t) := by
  ext x
  simp only [Profile.tr_apply, strip_apply, Z.t_mul, Z.t_inv, Z.g_mul, Z.g_inv,
    show (x.t + -z.t ∈ Ioo a b) = (x.t ∈ Ioo (a + z.t) (b + z.t)) by
      simp only [mem_Ioo]; grind]
  split
  · change harm q ((x.g : ℍ) * (z.g : ℍ)⁻¹) / _ = _
    rw [harm_mul_inv_right, Z.rho_mul, Z.rho_inv, Z.mark, mul_smul_comm,
      harm_smul _ _ z.rho_nonneg]
    field_simp [x.rho_ne, z.rho_ne]
  · rfl

theorem tl_strip :
    (strip G q a b).tl z = strip G (z.mark * q) (a + z.t) (b + z.t) := by
  ext x
  simp only [Profile.tl_apply, strip_apply, Z.t_mul, Z.t_inv, Z.g_mul, Z.g_inv,
    show (-z.t + x.t ∈ Ioo a b) = (x.t ∈ Ioo (a + z.t) (b + z.t)) by
      simp only [mem_Ioo]; grind]
  split
  · change harm q ((z.g : ℍ)⁻¹ * (x.g : ℍ)) / _ = _
    rw [harm_mul_inv_left, Z.rho_mul, Z.rho_inv, Z.mark, smul_mul_assoc,
      harm_smul _ _ z.rho_nonneg]
    field_simp [x.rho_ne, z.rho_ne]
  · rfl

end strip

def profileHom : WaveSum →+ Profile G :=
  lift fun w => strip G ((w.b-w.a)⁻¹ • w.q) w.a w.b

/-- Interpret a wave sum as an actual profile over the specified phase group. -/
def profile (P : WaveSum) (G : PhaseGroup) : Profile G :=
  profileHom G P

variable (P Q : WaveSum)

theorem profileHom_apply : profileHom G P = P.profile G := rfl

@[simp] theorem profile_zero : (0 : WaveSum).profile G = 0 :=
  map_zero (profileHom G)

@[simp] theorem profile_add : (P + Q).profile G = P.profile G + Q.profile G :=
  map_add (profileHom G) P Q

@[simp] theorem profile_sum {ι : Type*} (s : Finset ι) (f : ι → WaveSum) :
    (∑ i ∈ s, f i).profile G = ∑ i ∈ s, (f i).profile G :=
  map_sum (profileHom G) f s

theorem profile_gen (w : Wave) :
    (gen w).profile G = strip G ((w.b-w.a)⁻¹ • w.q) w.a w.b :=
  lift_gen _ _

theorem profile_single (q : ℍ) {a b : ℝ} (hl : 1 < b-a) :
    (single q a b).profile G = strip G ((b-a)⁻¹ • q) a b := by
  by_cases hq : q = 0
  · simp [hq]
  rw [single_eq_gen hl hq, profile_gen]

@[simp] theorem lsc_profile : (P.profile G).Lsc := by
  induction P with
  | zero => simp
  | add P Q hp hq => rw [profile_add]; exact hp.add hq
  | single q a b hl _ => rw [profile_single _ _ hl]; exact lsc_strip _ _ _ _

theorem profile_single_apply {G : PhaseGroup} (q : ℍ) {a b : ℝ}
    (hl : 1 < b-a) (z : Z G) :
    (single q a b).profile G z =
      if z.t ∈ Ioo a b then harm q z.g / (b-a) / z.rho else 0 := by
  have hne : 0 < b-a := zero_lt_one.trans hl
  rw [profile_single _ _ hl, strip_apply,
    harm_smul _ _ (inv_nonneg.mpr hne.le), inv_mul_eq_div]

theorem profile_pos {G : PhaseGroup} (z : Z G) :
    0 < P.profile G z ↔ z.t ∈ P.support := by
  induction P with
  | zero => simp
  | add P Q hp hq =>
    rw [profile_add, Profile.add_apply, support_add, mem_union, ← hp, ← hq]
    have := (P.profile G).nonneg z
    have := (Q.profile G).nonneg z
    grind
  | single q a b hl hq =>
    rw [support_single hl hq, profile_single_apply _ hl]
    split
    · exact iff_of_true (div_pos (div_pos (harm_pos hq _) (zero_lt_one.trans hl)) z.rho_pos) ‹_›
    · exact iff_of_false (lt_irrefl _) ‹_›

theorem profile_ne_zero {G : PhaseGroup} (z : Z G) :
    P.profile G z ≠ 0 ↔ z.t ∈ P.support := by
  rw [← profile_pos]; exact ((P.profile G).nonneg z).lt_iff_ne'.symm

theorem support_profile :
    Function.support (P.profile G) = Z.t ⁻¹' P.support :=
  Set.ext (profile_ne_zero P)

@[simp] theorem profile_eq_zero : P.profile G = 0 ↔ P = 0 := by
  induction P with
  | zero => simp
  | add P Q hp hq =>
    constructor
    · rw [profile_add, add_eq_zero, hp, hq]
      rintro ⟨rfl,rfl⟩; simp
    · intro h; rw [h, profile_zero]
  | single q a b hl hq =>
    obtain ⟨t, ht⟩ := nonempty_Ioo.mpr (show a < b by linarith)
    have h := (profile_ne_zero (single q a b) (Z.e t : Z G)).mpr
      (by rw [support_single hl hq]; exact ht)
    constructor
    · intro he
      rw [he] at h; exact (h rfl).elim
    · intro he; rw [he, profile_zero]

@[simp] theorem profile_smul (r : ℝ) : (r • P).profile G = r • P.profile G := by
  induction P with
  | zero => simp
  | add => simp [*, smul_add]
  | single q a b hl _ =>
    rw [smul_single, profile_single _ _ hl, profile_single _ _ hl, smul_strip, smul_comm]

@[simp] theorem profile_star : (star P).profile G = star (P.profile G) := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl _ =>
    rw [star_single, profile_single _ _ (by linarith), profile_single _ _ hl,
      star_strip, Quaternion.star_smul]
    rw [show -a - -b = b - a by ring]

@[simp] theorem profile_tr {G : PhaseGroup} (z : Z G) :
    (P.tr z).profile G = (P.profile G).tr z := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl _ =>
    rw [tr_single, profile_single _ _ (by linarith), profile_single _ _ hl,
      tr_strip, add_sub_add_right_eq_sub, smul_mul_assoc]

@[simp] theorem profile_tl {G : PhaseGroup} (z : Z G) :
    (P.tl z).profile G = (P.profile G).tl z := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl _ =>
    rw [tl_single, profile_single _ _ (by linarith), profile_single _ _ hl,
      tl_strip, add_sub_add_right_eq_sub, mul_smul_comm]

@[simp] theorem profile_shift (t : ℝ) :
    (P.shift t).profile G = (P.profile G).tr (Z.e t) := by
  rw [← tr_e (G := G), profile_tr]

theorem profile_shift_left (t : ℝ) :
    (P.shift t).profile G = (P.profile G).tl (Z.e t) := by
  rw [← tl_e (G := G), profile_tl]

@[simp] theorem profile_weight (s t : ℝ) :
    (P.weight s t).profile G = Real.exp t • (P.profile G).tr (Z.e (s-t)) := by
  rw [weight, profile_smul, profile_shift]

end OAI.NumberTheory.BSD.WaveSum
