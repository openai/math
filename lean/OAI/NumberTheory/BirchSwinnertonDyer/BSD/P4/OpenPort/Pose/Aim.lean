module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.CruiseG
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Finite frames and step increments
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.OpenPort.Pose

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth

/-- A weighted sum of interval cuts at price 2^{-d}. -/
structure Frame (l r : ℝ) (z : ℂ) (d : ℕ) where
  keys : Finset (ℤ × ℤ)
  cell : ℤ × ℤ → Set ℝ
  coeff : ℤ × ℤ → ℂ
  interval (k) : (cell k).OrdConnected
  inside (k) : cell k ⊆ Set.Icc l r
  pairwise : Pairwise (Function.onFun Disjoint cell)
  card : (keys.card : ℝ) ≤ Real.exp (16 * (slopeHeight z + d + ell (r-l)))
  price : ∀ k ∈ keys, ‖coeff k‖ ≤ 32/2^d

/-- Evaluated on a field of cuts. -/
def Frame.take {l r : ℝ} {z : ℂ} {d : ℕ} (F : Frame l r z d)
    {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] {X : C}
    (p : Set ℝ → (X ⟶ X)) : X ⟶ X :=
  ∑ k ∈ F.keys, F.coeff k • p (F.cell k)

end BSD.P4.OpenPort.Pose

namespace BSD.P4.OpenPort.Pose

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
open scoped Real

structure Aff where
  slope : ℝ
  base : ℝ

namespace Aff

def val (f : Aff) (s : ℝ) := f.slope * s + f.base

instance : CoeFun Aff (fun _ => ℝ → ℝ) := ⟨val⟩

variable (f : Aff)

lemma apply (s : ℝ) : f s = f.slope * s + f.base := rfl

lemma sub (s t : ℝ) : f s - f t = f.slope * (s-t) := by
  rw [apply, apply]
  ring

lemma pre {U : Set ℝ} (h : U.OrdConnected) :
    (f ⁻¹' U).OrdConnected := by
  rcases le_total 0 f.slope with h'|h'
  · exact h.preimage_mono fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h h') _
  · exact h.preimage_anti fun _ _ h => add_le_add_left (mul_le_mul_of_nonpos_left h h') _

def scale (r : ℝ) : Aff := ⟨r * f.slope, r * f.base⟩

lemma scale_apply (r s : ℝ) : f.scale r s = r * f s := by
  simp only [apply, scale]
  ring

def low (l r : ℝ) := min (f l) (f r)
def high (l r : ℝ) := max (f l) (f r)

lemma range {l r s : ℝ} (hs : s ∈ Set.Icc l r) :
    f s ∈ Set.Icc (f.low l r) (f.high l r) :=
  (f.pre Set.ordConnected_Icc).out ⟨min_le_left .., le_max_left ..⟩
    ⟨min_le_right .., le_max_right ..⟩ hs

end Aff

def τ : ℂ := 2 * π * Complex.I

lemma τ_re : τ.re = 0 := by simp [τ]

lemma norm_τ : ‖τ‖ ≤ 8 := by
  rw [τ, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num
  linarith [Real.pi_lt_four]

def bin (d : ℕ) (x : ℝ) : ℤ := ⌊2^d * x⌋
def head (d : ℕ) (x : ℝ) : ℝ := bin d x / (2^d : ℝ)

lemma head_nonneg (d : ℕ) {x : ℝ} (h : 0 ≤ x) : 0 ≤ head d x := by
  unfold head bin
  positivity

lemma head_error (d : ℕ) (x : ℝ) : |x - head d x| ≤ 1/2^d := by
  apply (le_div_iff₀' (by positivity)).mpr
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^d), ← abs_mul,
    head, mul_sub, mul_div_cancel₀ _ (by positivity)]
  rw [bin, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

lemma bin_lt_iff {d : ℕ} {x y : ℝ} (h : bin d x = bin d y) (n : ℕ) :
    x < n ↔ y < n := by
  have (t : ℝ) : bin d t < 2^d * (n : ℤ) ↔ t < (n : ℝ) := by
    rw [bin, Int.floor_lt]
    push_cast
    exact mul_lt_mul_iff_right₀ (by positivity)
  rw [← this, ← this, h]

lemma bin_prev {d : ℕ} {x y : ℝ} (h : bin (d+1) x = bin (d+1) y) :
    bin d x = bin d y := by
  have (t : ℝ) : bin (d+1) t / 2 = bin d t := by
    rw [bin, pow_succ', mul_assoc]
    simpa [bin] using Int.cast_mul_floor_div_cancel_of_pos (by decide : (0:ℤ) < 2) (2^d*t)
  rw [← this, ← this, h]

/-- Step value `g_d` (periodicity means the second argument need not be reduced mod one). -/
def pulse (d : ℕ) (a b : ℝ) : ℂ :=
  if a < d + 1 then Complex.exp (-head d a + -head d b * τ) else 0

def delta : ℕ → ℝ → ℝ → ℂ
  | 0 => pulse 0
  | d+1 => fun a b => pulse (d+1) a b - pulse d a b

private lemma real_part (a b : ℝ) : (-a + -b * τ : ℂ).re = -a := by
  simp [τ_re]

private lemma lip (x y : ℂ) (hx : x.re ≤ 0) (hy : y.re ≤ 0) :
    ‖Complex.exp x - Complex.exp y‖ ≤ ‖x-y‖ := by
  nth_rw 2 [← one_mul ‖_‖]
  have s : Convex ℝ {x : ℂ | x.re ≤ 0} := convex_halfSpace_le (.mk Complex.add_re Complex.smul_re) _
  refine s.norm_image_sub_le_of_norm_deriv_le (fun _ _ => Complex.differentiableAt_exp) ?_ hy hx
  intro z hz
  rw [Complex.deriv_exp, Complex.norm_exp]
  exact Real.exp_le_one_iff.mpr hz

private lemma pulse_error (d : ℕ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ‖pulse d a b - Complex.exp (-a + -b * τ)‖ ≤ 9 / 2^d := by
  rw [pulse]; split
  · refine (lip _ _ (by rw [real_part]; exact neg_nonpos.mpr (head_nonneg d ha))
      (by rw [real_part]; exact neg_nonpos.mpr ha)).trans ?_
    rw [show _ - (-a + -b * τ : ℂ) =
      ((a - head d a : ℝ) : ℂ) + ((b - head d b : ℝ) : ℂ) * τ by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (add_le_add (head_error ..)
      (mul_le_mul (head_error ..) norm_τ (norm_nonneg _) (by positivity))).trans ?_
    exact le_of_eq (by ring)
  · rename_i h
    rw [zero_sub, norm_neg, Complex.norm_exp, real_part, le_div_iff₀ (by positivity)]
    have : (2:ℝ)^d ≤ Real.exp d := by
      rw [← mul_one (d : ℝ), Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)

lemma delta_price (d : ℕ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ‖delta d a b‖ ≤ 32 / 2^d := by
  cases d with
  | zero =>
    rw [delta, pulse]; split
    · rw [Complex.norm_exp, real_part]
      exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (head_nonneg _ ha))).trans (by norm_num)
    · norm_num
  | succ d =>
    rw [delta]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (-a + -b * τ)) _).trans ?_
    rw [norm_sub_rev _ (pulse d a b)]
    refine (add_le_add (pulse_error _ ha b) (pulse_error _ ha b)).trans ?_
    rw [pow_succ]
    field_simp
    norm_num

/-- A time interval and complex evaluation point. -/
structure Aim where
  l : ℝ
  r : ℝ
  le : l ≤ r
  z : ℂ

namespace Aim

variable (q : Aim)

abbrev shift := typeShift q.l q.r q.z

def a : Aff := ⟨q.z.re, q.shift⟩
def b : Aff := ⟨q.z.im / (2*π), 0⟩

abbrev domain : Set ℝ := Set.Icc q.l q.r

lemma a_nonneg {s} (hs : s ∈ q.domain) : 0 ≤ q.a s := by
  change 0 ≤ q.z.re * s + typeShift q.l q.r q.z
  linarith [le_typeShift hs q.z]

def gate (n : ℕ) : Set ℝ := q.a ⁻¹' Set.Iio ↑n

lemma gate_interval (n : ℕ) : (q.gate n).OrdConnected := q.a.pre Set.ordConnected_Iio

def patch (d : ℕ) : Set ℝ := q.domain ∩ q.gate (d+1)

lemma a_lt {d : ℕ} {s : ℝ} (h : s ∈ q.patch d) : q.a s < d + 1 := by
  simpa using (show q.a s < (d+1 : ℕ) from h.2)

lemma a_diff {d : ℕ} {s t : ℝ} (hs : s ∈ q.patch d) (ht : t ∈ q.patch d) :
    |q.a s - q.a t| ≤ d + 1 := by
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (q.a_nonneg ht.1)).trans (q.a_lt hs).le,
    (sub_le_self _ (q.a_nonneg hs.1)).trans (q.a_lt ht).le⟩

lemma diameter {d : ℕ} {s t : ℝ} (hs : s ∈ q.patch d) (ht : t ∈ q.patch d) :
    (1+|q.z.re|) * |s-t| ≤ q.r-q.l + (d+1) := by
  rw [add_mul, one_mul, ← abs_mul, show q.z.re * (s-t) = _ from (q.a.sub s t).symm]
  exact add_le_add (abs_sub_le_iff.mpr
    ⟨sub_le_sub hs.1.2 ht.1.1, sub_le_sub ht.1.2 hs.1.1⟩) (q.a_diff hs ht)

def key (d : ℕ) (s : ℝ) := (bin d (q.a s), bin d (q.b s))

lemma key_prev {d : ℕ} {s t : ℝ} (h : q.key (d+1) s = q.key (d+1) t) :
    q.key d s = q.key d t :=
  Prod.ext (bin_prev (congr_arg Prod.fst h)) (bin_prev (congr_arg Prod.snd h))

def cell (d : ℕ) (k : ℤ × ℤ) : Set ℝ := {s | s ∈ q.patch d ∧ q.key d s = k}

lemma interval (d : ℕ) (k : ℤ × ℤ) : (q.cell d k).OrdConnected := by
  have h : (q.patch d).OrdConnected := Set.ordConnected_Icc.inter (q.gate_interval _)
  have mono : Monotone (bin d) := fun _ _ hab =>
    Int.floor_mono (mul_le_mul_of_nonneg_left hab (by positivity))
  rw [show q.cell d k =
      q.patch d ∩ (q.a ⁻¹' (bin d ⁻¹' {k.1}) ∩ q.b ⁻¹' (bin d ⁻¹' {k.2})) by
    apply Set.ext; intro s; simp [cell,key,Prod.ext_iff]; tauto]
  exact h.inter ((q.a.pre (Set.ordConnected_singleton.preimage_mono mono)).inter
    (q.b.pre (Set.ordConnected_singleton.preimage_mono mono)))

private lemma bin_sub {d : ℕ} {R : ℝ} (hR : 2 ≤ R) (h₀ : 2^d ≤ R)
    {x y : ℝ} (h : |x-y| ≤ R^3) :
    |(bin d x : ℝ) - bin d y| ≤ R^5 := by
  have h₁ : 1 ≤ R := by linarith
  have hr : 1 + 2^d * |x-y| ≤ R^5 := by
    refine (add_le_add (one_le_pow₀ (n := 4) h₁)
      (mul_le_mul h₀ h (abs_nonneg _) (by linarith))).trans ?_
    convert! mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ R^4) using 1 <;> ring
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^d), ← abs_mul, mul_sub] at hr
  refine le_trans ?_ hr
  unfold bin
  generalize (2:ℝ)^d * x = a
  generalize (2:ℝ)^d * y = b
  rw [abs_le]
  constructor
  · linarith only [Int.lt_floor_add_one a, Int.floor_le b, neg_le_abs (a-b)]
  · linarith only [Int.lt_floor_add_one b, Int.floor_le a, le_abs_self (a-b)]

private lemma span_b {d : ℕ} {R : ℝ} (hR : 2 ≤ R) (h₁ : d + 1 ≤ R)
    (h₂ : |q.z.im| ≤ R * (1+|q.z.re|)) (h₃ : q.r-q.l ≤ R)
    {s t : ℝ} (hs : s ∈ q.patch d) (ht : t ∈ q.patch d) :
    |q.b s - q.b t| ≤ R^3 := by
  have hR₀ : 0 ≤ R := by linarith
  have : |q.b.slope| ≤ R * (1+|q.z.re|) := by
    refine le_trans ?_ h₂
    change |q.z.im / (2*π)| ≤ _
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three, le_abs_self (2*π)])
  rw [q.b.sub, abs_mul]
  calc
    _ ≤ R * ((1+|q.z.re|) * |s-t|) := by rw [← mul_assoc]; gcongr
    _ ≤ R * (R+R) := by
      exact mul_le_mul_of_nonneg_left ((q.diameter hs ht).trans (add_le_add h₃ h₁)) hR₀
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hR (sq_nonneg R)]

private lemma cover (d : ℕ) {R : ℝ} (hR : 2 ≤ R) (h₀ : 2^d ≤ R) (h₁ : d + 1 ≤ R)
    (h₂ : |q.z.im| ≤ R * (1+|q.z.re|)) (h₃ : q.r-q.l ≤ R) :
    ∃ s : Finset (ℤ × ℤ), (s.card : ℝ) ≤ R^16 ∧ ∀ t ∈ q.patch d, q.key d t ∈ s := by
  rcases Set.eq_empty_or_nonempty (q.patch d) with h|⟨u,hu⟩
  · exact ⟨∅, by simpa using (by positivity : 0 ≤ R^16), by simp [h]⟩
  let s (k : ℤ) := Finset.Icc (k-⌊R^5⌋) (k+⌊R^5⌋)
  have hR₁ : 1 ≤ R := by linarith
  have card (k : ℤ) : ((s k).card : ℝ) ≤ R^8 := by
    have h : (0 : ℤ) ≤ ⌊R^5⌋ := by positivity
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    have hn : 3*R^5 ≤ R^8 := by
      rw [show R^8 = R^3 * R^5 by ring]
      gcongr
      exact (by norm_num : (3:ℝ) ≤ 2^3).trans (by gcongr)
    linarith only [hn, Int.floor_le (R^5), one_le_pow₀ (n := 5) hR₁]
  refine ⟨s (q.key d u).1 ×ˢ s (q.key d u).2, ?_, ?_⟩
  · rw [Finset.card_product, Nat.cast_mul, show R^16 = R^8 * R^8 by ring]
    exact mul_le_mul (card _) (card _) (by positivity) (by positivity)
  intro t ht
  have inc {x y : ℝ} (h : |x-y| ≤ R^3) : bin d x ∈ s (bin d y) := by
    have : |bin d x-bin d y| ≤ ⌊R^5⌋ := by
      rw [Int.le_floor]
      push_cast
      exact bin_sub hR h₀ h
    rw [Finset.mem_Icc]
    rw [abs_le] at this
    omega
  exact Finset.mem_product.mpr
    ⟨inc (((q.a_diff ht hu).trans h₁).trans (le_self_pow₀ hR₁ (by decide))),
      inc (q.span_b hR h₁ h₂ h₃ ht hu)⟩

lemma exists_keys (d : ℕ) : ∃ s : Finset (ℤ × ℤ),
    (s.card : ℝ) ≤ Real.exp (16 * (slopeHeight q.z + d + ell (q.r-q.l))) ∧
    ∀ k, k ∈ s ↔ (q.cell d k).Nonempty := by
  classical
  rw [show (16:ℝ) = (↑(16:ℕ)) by norm_num, Real.exp_nat_mul]
  let R := Real.exp (slopeHeight q.z + d + ell (q.r-q.l))
  have hz := one_le_slopeHeight q.z
  have hl := ell_nonneg (q.r-q.l)
  have hd : Real.exp d ≤ R := Real.exp_le_exp.mpr (by linarith)
  suffices ∃ s : Finset (ℤ × ℤ), (s.card : ℝ) ≤ R^16 ∧ ∀ t ∈ q.patch d, q.key d t ∈ s by
    obtain ⟨s,hs,ht⟩ := this
    refine ⟨s.filter (fun k => (q.cell d k).Nonempty), ?_, ?_⟩
    · exact (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hs
    · intro k
      rw [Finset.mem_filter, and_iff_right_iff_imp]
      rintro ⟨t,ht',rfl⟩
      exact ht t ht'
  refine q.cover d ?_ ?_ ((Real.add_one_le_exp _).trans hd) ?_ ?_
  · exact (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith))
  · refine le_trans ?_ hd
    rw [← mul_one (d:ℝ), Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp 1]
  · rw [← div_le_iff₀ (by positivity)]
    refine (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    unfold slopeHeight
    linarith
  · exact (le_abs_self _).trans ((by rw [exp_ell]; linarith : _ ≤ Real.exp (ell (q.r-q.l))).trans
      (Real.exp_le_exp.mpr (by linarith)))

def sample (d : ℕ) (k : ℤ × ℤ) : ℝ :=
  Classical.epsilon (fun s => s ∈ q.cell d k)

lemma sample_mem {d : ℕ} {k : ℤ × ℤ} (h : (q.cell d k).Nonempty) :
    q.sample d k ∈ q.cell d k :=
  Classical.epsilon_spec h

def frame (d : ℕ) : Frame q.l q.r q.z d where
  keys := (q.exists_keys d).choose
  cell := q.cell d
  coeff k := delta d (q.a (q.sample d k)) (q.b (q.sample d k))
  interval := q.interval d
  inside _ _ hs := hs.1.1
  pairwise := fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.2.symm.trans hj.2)
  card := (q.exists_keys d).choose_spec.1
  price k hk := delta_price d (q.a_nonneg (q.sample_mem
    (((q.exists_keys d).choose_spec.2 k).mp hk)).1.1) _

lemma mem_keys {d : ℕ} {k : ℤ × ℤ} :
    k ∈ (q.frame d).keys ↔ (q.cell d k).Nonempty :=
  (q.exists_keys d).choose_spec.2 k

end Aim
end BSD.P4.OpenPort.Pose

end OAI.NumberTheory.BirchSwinnertonDyer
