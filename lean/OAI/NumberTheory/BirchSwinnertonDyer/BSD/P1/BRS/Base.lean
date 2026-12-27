module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Set Filter MeasureTheory
open scoped Real Topology

def strip : Set ℂ := {s | s.re ∈ Ioo 0 1}
def S (z : ℂ) := -z⁻¹
def phi (s z : ℂ) := (-I * z) ^ (-s / 2)
def q (z : ℂ) := cexp (π * I * z)

structure Region (z : ℂ) : Prop where
  im : 0 < z.im
  re : |z.re| ≤ 1
  one : 1 ≤ ‖z‖

/-- Modular λ. -/
def mlam (z : ℂ) := 1 - jacobiTheta (z + 1) ^ 4 / jacobiTheta z ^ 4

def j (z : ℂ) := mlam z * (1 - mlam z) / 16

def base (z : ℂ) := jacobiTheta z * (1 - 2 * mlam z)

/-- Modular minus kernel. -/
def ker (z v : ℂ) := base z * jacobiTheta v ^ 3 / (1 - j z * (j v)⁻¹)

/-- Straightening coordinate, sends semicircle to vertical axis. -/
def tau (z : ℂ) := 2 * (1 + z ^ 2) / (1 - z ^ 2)

def band : Set ℂ := {t | t.re ∈ Icc (-(1/2)) 0}

/-- Inverse straightening map (on band). -/
def u (t : ℂ) := I * (((2 - t) / (2 + t)) ^ (1/2 : ℂ))

def den (z t : ℂ) := 1 - j z * (j (u t))⁻¹
def density (t : ℂ) := jacobiTheta (u t) ^ 3 * deriv u t
def form (z t : ℂ) := base z * density t / den z t
def diff (s z t : ℂ) := form z t * phi s (u t)

/-- The arc integral, or its deformation onto the vertical at x in τ coordinates. -/
def arc (s z : ℂ) (x : ℝ) := I / 2 * ∫ y : ℝ, diff s z (x + I * y)

/-- Extract q-coefficient horizontally at given height. -/
def extract (f : ℂ → ℂ) (h : ℝ) (n : ℕ) :=
  (1 / 2 : ℂ) * ∫ x : ℝ in Ioc (-1) 1, (q (x + I * h))⁻¹ ^ n * f (x + I * h)

/-- On the semicircle, the kernel q-coefficients. -/
def kerCoeff (n : ℕ) (v : ℂ) := extract (fun z => ker z v) 2 n

def alpha (s : ℂ) (n : ℕ) :=
  I / 2 * ∫ y : ℝ,
    kerCoeff n (u (I * y)) * deriv u (I * y) * phi s (u (I * y))

/-! Interfaces for this proof. -/

/-- Modular identities, geometry and estimates used for the arc integral. -/
structure Modular : Prop where
  j_periodic : Function.Periodic j 2
  base_periodic : Function.Periodic base 2
  j_analytic {z : ℂ} : 0 < z.im → AnalyticAt ℂ j z
  base_analytic {z : ℂ} : 0 < z.im → AnalyticAt ℂ base z
  j_ne {z : ℂ} : 0 < z.im → j z ≠ 0
  j_S {z : ℂ} : 0 < z.im → j (S z) = j z
  base_S {z : ℂ} : 0 < z.im → phi 1 z * base (S z) = -base z
  tau_analytic {z : ℂ} : 0 < z.im → AnalyticAt ℂ tau z
  tau_S {z : ℂ} : 0 < z.im → tau (S z) = -tau z
  tau_zero {z : ℂ} : 0 < z.im → ((tau z).re = 0 ↔ ‖z‖ = 1)
  tau_neg {z : ℂ} : 0 < z.im → ((tau z).re < 0 ↔ 1 < ‖z‖)
  u_analytic {t : ℂ} : t ∈ band → AnalyticAt ℂ u t
  u_region {t : ℂ} : t ∈ band → Region (u t)
  density_analytic {t : ℂ} : t ∈ band → AnalyticAt ℂ density t
  den_zero {z t : ℂ} : Region z → 1 < ‖z‖ → t ∈ band → (den z t = 0 ↔ t = tau z)
  den_deriv {z : ℂ} : Region z → 1 < ‖z‖ → tau z ∈ band →
    u (tau z) = z ∧
    HasDerivAt (den z) (π * I * base z * density (tau z)) (tau z) ∧
    base z * density (tau z) ≠ 0
  taper : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ band,
    ‖density t‖ ≤ C * rexp (-|t.im|) ∧
    ‖(j (u t))⁻¹‖ ≤ C * rexp (-|t.im|)
  separated {ε : ℝ} : 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ z, Region z → ∀ t ∈ band, ε ≤ |t.re - (tau z).re| →
    1 ≤ C * ‖den z t‖ ∧
    ‖form z t‖ ≤ C * rexp (-abs (|t.im| - |(tau z).im|))

/-- The minus kernel construction. -/
structure Solution (G : ℂ → ℂ → ℂ) : Prop where
  periodic {s : ℂ} : s ∈ strip → Function.Periodic (G s) 2
  analytic {s z : ℂ} : s ∈ strip → 0 < z.im → AnalyticAt ℂ (G s) z
  inversion {s z : ℂ} : s ∈ strip → 0 < z.im →
    G s z + phi 1 z * G s (S z) = phi s z + phi (1 - s) z
  arc_eq {s z : ℂ} : s ∈ strip → Region z → 1 < ‖z‖ → G s z = arc s z 0
  integrable {s z : ℂ} : s ∈ strip → Region z → 1 < ‖z‖ →
    Integrable (fun y : ℝ => diff s z (I * y))
  bound {K : Set ℂ} : IsCompact K → K ⊆ strip →
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ z, Region z → ‖G s z‖ ≤ C

structure Expansion (G : ℂ → ℂ → ℂ) : Prop extends Solution G where
  series {s z : ℂ} : s ∈ strip → 0 < z.im →
    HasSum (fun n : ℕ => alpha s n * q z ^ n) (G s z)
  rapid {s : ℂ} : s ∈ strip → ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 1 ≤ x → ‖G s (I * x) - alpha s 0‖ ≤ C * rexp (-x)
  cumulative {K : Set ℂ} : IsCompact K → K ⊆ strip →
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ X : ℝ, 1 ≤ X →
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, alpha s n‖ ≤ C * √X * (1 + Real.log X)

/-! Elementary facts about inversion and the powers. -/

variable {s z : ℂ}

lemma upper_ne (h : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at h

lemma eventually_upper (h : 0 < z.im) : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
  continuous_im.continuousAt.eventually (lt_mem_nhds h)

lemma isOpen_strip : IsOpen strip :=
  isOpen_Ioo.preimage continuous_re

lemma one_sub_mem_strip (hs : s ∈ strip) : (1 - s) ∈ strip := by
  obtain ⟨h, h'⟩ := hs
  constructor <;> simp only [sub_re, one_re] <;> linarith

lemma S_S (z : ℂ) : S (S z) = z := by simp [S]

lemma im_S (z : ℂ) : (S z).im = z.im / ‖z‖ ^ 2 := by
  simp [S, normSq_eq_norm_sq, neg_div]

lemma im_S_pos (h : 0 < z.im) : 0 < (S z).im := by
  have := norm_pos_iff.mpr (upper_ne h)
  rw [im_S]
  positivity

lemma norm_S (z : ℂ) : ‖S z‖ = ‖z‖⁻¹ := by simp [S]

lemma analyticAt_S (h : 0 < z.im) : AnalyticAt ℂ S z :=
  (analyticAt_id.inv (upper_ne h)).neg

lemma neg_I_slit (h : 0 < z.im) : -I * z ∈ slitPlane :=
  Or.inl (by simpa)

lemma analyticAt_phi (s : ℂ) (h : 0 < z.im) : AnalyticAt ℂ (phi s) z :=
  (analyticAt_const.mul analyticAt_id).cpow analyticAt_const (neg_I_slit h)

lemma phi_mul_S (s : ℂ) (h : 0 < z.im) :
    phi 1 z * phi s (S z) = phi (1 - s) z := by
  have ha : (-I * z).arg < π := arg_lt_pi_iff.mpr (.inl (by simpa using h.le))
  unfold phi
  rw [show -I * S z = (-I * z)⁻¹ by simp [S, mul_comm],
    inv_cpow _ _ ha.ne, ← cpow_neg, ← cpow_add _ _ (slitPlane_ne_zero (neg_I_slit h))]
  congr 1
  ring

lemma phi_one_mul_S (h : 0 < z.im) : phi 1 z * phi 1 (S z) = 1 := by
  rw [phi_mul_S _ h]
  simp [phi]

lemma phi_bound {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖phi s z‖ ≤ C := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (show Continuous (fun s : ℂ => (-s / 2).im) by fun_prop).continuousOn
  refine ⟨rexp (π * A), Real.exp_pos _, fun s h z hz => ?_⟩
  have hn : 1 ≤ ‖-I * z‖ := by simpa [norm_mul]
  unfold phi
  rw [norm_cpow_of_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le hn)), div_eq_mul_inv,
    ← Real.exp_neg]
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_le_one_of_one_le_of_nonpos hn ?_) (Real.exp_pos _).le).trans ?_
  · have := (hs h).1
    simp
    linarith
  rw [one_mul, Real.exp_le_exp]
  apply (neg_le_abs _).trans
  rw [abs_mul]
  gcongr
  exacts [abs_arg_le_pi _, hA _ h]

/-! A termination measure for reduction by translation and inversion. -/

def rows (z : ℂ) (r : ℝ) : Set (ℤ × ℤ) := {p | ‖p.1 * z + p.2‖ < r}

def depth (z : ℂ) := (rows z 1).ncard

private lemma rows_finite (hz : 0 < z.im) : (rows z 1).Finite := by
  let b (r : ℝ) : Set ℤ := Icc (-⌈r⌉) ⌈r⌉
  have hb {r : ℝ} {c : ℤ} (h : |(c : ℝ)| ≤ r) : c ∈ b r := by
    apply abs_le.mp
    exact_mod_cast h.trans (Int.le_ceil _)
  have fb (r) : (b r).Finite := finite_Icc _ _
  apply ((fb (1 / z.im)).prod (fb (1 + 1 / z.im * ‖z‖))).subset
  rintro ⟨c, d⟩ (h : ‖c * z + d‖ < 1)
  have hc : |(c : ℝ)| ≤ 1 / z.im := by
    apply (le_div_iff₀ hz).mpr
    simpa [abs_mul, abs_of_pos hz] using (abs_im_le_norm _).trans h.le
  refine ⟨hb hc, hb (c := d) ?_⟩
  calc
    |(d : ℝ)| = ‖c * z + d - c * z‖ := by simp
    _ ≤ ‖c * z + d‖ + ‖c * z‖ := norm_sub_le _ _
    _ ≤ 1 + _ := by rw [norm_mul, norm_intCast]; gcongr

lemma depth_periodic_one : Function.Periodic depth 1 := by
  intro z
  apply ncard_congr (fun p _ => (p.1, p.1 + p.2))
  · rintro ⟨c, d⟩ (h : ‖c * (z + 1) + d‖ < 1)
    simpa [rows, mul_add, add_assoc] using h
  · rintro ⟨a, b⟩ ⟨c, d⟩ _ _
    simp +contextual
  · rintro ⟨c, d⟩ (h : ‖c * z + d‖ < 1)
    refine ⟨(c, -c + d), ?_, by simp⟩
    simpa [rows, mul_add, add_assoc] using h

lemma depth_periodic : Function.Periodic depth 2 := by
  simpa using depth_periodic_one.int_mul 2

lemma depth_S_lt (hz : 0 < z.im) (hn : ‖z‖ < 1) : depth (S z) < depth z := by
  have h0 := upper_ne hz
  have h : rows z ‖z‖ ⊂ rows z 1 := by
    constructor
    · exact fun _ h => lt_trans h hn
    · exact fun h => by simpa [rows] using h (show (1, 0) ∈ rows z 1 by simpa [rows])
  refine lt_of_le_of_lt ?_ (ncard_lt_ncard h (rows_finite hz))
  refine ncard_le_ncard_of_injOn (fun p => (p.2, -p.1)) ?_ ?_ ((rows_finite hz).subset h.1)
  · rintro ⟨c, d⟩ (h : ‖c * S z + d‖ < 1)
    have := mul_lt_mul_of_pos_right h (norm_pos_iff.mpr h0)
    rw [← norm_mul, one_mul] at this
    simpa [rows, add_mul, S, mul_assoc, h0, add_comm] using this
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _
    simp; aesop

/-! Folding into a strip. -/

def fold (z : ℂ) : ℂ := ⟨toIcoMod zero_lt_two (-1) z.re, z.im⟩

lemma im_fold (z : ℂ) : (fold z).im = z.im := rfl

lemma abs_re_fold (z : ℂ) : |(fold z).re| ≤ 1 := by
  have : (fold z).re ∈ Ico (-1) (-1 + 2) := toIcoMod_mem_Ico ..
  norm_num at this
  exact abs_le.mpr ⟨this.1, this.2.le⟩

lemma fold_periodic : Function.Periodic fold 2 := by
  intro z
  simp [fold, toIcoMod_add_right]

lemma exists_fold (z : ℂ) : ∃ n : ℤ, fold z = z + n * 2 := by
  use -toIcoDiv zero_lt_two (-1) z.re
  rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  apply Complex.ext <;> simp [fold, toIcoMod_add_toIcoDiv_mul]

lemma apply_fold {α : Type*} {f : ℂ → α} (hf : Function.Periodic f 2) (z : ℂ) :
    f (fold z) = f z := by
  obtain ⟨n, hn⟩ := exists_fold z
  rw [hn, hf.int_mul]

lemma fold_fold (z : ℂ) : fold (fold z) = fold z := apply_fold fold_periodic z

lemma depth_fold (z : ℂ) : depth (fold z) = depth z := apply_fold depth_periodic z

lemma fold_of_Ico (h : z.re ∈ Ico (-1) 1) : fold z = z :=
  Complex.ext ((toIcoMod_eq_self _).mpr (by norm_num; exact h)) rfl

lemma fold_eq (h : |z.re| < 1) : fold z = z :=
  fold_of_Ico ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2⟩

lemma abs_re_lt_one (h : 0 < z.im) (hn : ‖z‖ ≤ 1) : |z.re| < 1 :=
  (abs_re_lt_norm.mpr h.ne').trans_le hn

lemma norm_fold (h : |z.re| ≤ 1) : ‖fold z‖ = ‖z‖ := by
  rw [abs_le] at h
  rcases h.2.lt_or_eq with hz|hz
  · rw [fold_of_Ico ⟨h.1, hz⟩]
  rw [← fold_periodic.sub_eq z, fold_of_Ico (by norm_num [hz])]
  norm_num [norm_def, normSq_apply, hz]

lemma norm_fold_le (z : ℂ) : ‖fold z‖ ≤ ‖z‖ := by
  rcases le_total |z.re| 1 with h|h
  · exact (norm_fold h).le
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm, normSq_apply, im_fold, ← pow_two, add_le_add_iff_right]
  exact sq_le_sq.mpr ((abs_re_fold z).trans h)

lemma continuous_norm_fold : Continuous fun z => ‖fold z‖ := by
  have h (z w : ℂ) : ‖fold z‖ - ‖fold w‖ ≤ dist z w := by
    obtain ⟨n, hn⟩ := exists_fold w
    rw [sub_le_iff_le_add, ← fold_periodic.int_mul n z, show z + n * 2 = z - w + fold w by
      rw [hn]; ring]
    rw [dist_eq_norm]
    exact (norm_fold_le _).trans (norm_add_le ..)
  apply LipschitzWith.continuous (K := 1)
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  exact ⟨h .., dist_comm w z ▸ h w z⟩

lemma analyticAt_of_fold {f : ℂ → ℂ} (hf : Function.Periodic f 2)
    (h : AnalyticAt ℂ f (fold z)) : AnalyticAt ℂ f z := by
  obtain ⟨n, hn⟩ := exists_fold z
  rw [hn] at h
  have : AnalyticAt ℂ (fun w => f (w + n * 2)) z :=
    h.comp (f := fun w : ℂ => w + n * 2) (analyticAt_id.add analyticAt_const)
  simpa only [hf.int_mul n _] using this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
