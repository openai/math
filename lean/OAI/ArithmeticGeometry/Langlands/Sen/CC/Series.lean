module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Banach-valued series tools for analytic interpolation

We control power series via bounded coefficients at a positive radius.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open Filter Topology IsUltrametricDist Finset

variable {A R : Type*}

def Controlled (r : ℝ) [Norm A] (a : ℕ → A) : Prop :=
  0 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ n, ‖a n‖ * r ^ n ≤ C

def ev [Monoid R] [NormedAddCommGroup A] [SMul R A] (a : ℕ → A) (z : R) : A :=
  ∑' n, z ^ n • a n

def cauchy [NonUnitalNonAssocRing A] (a b : ℕ → A) (n : ℕ) : A :=
  ∑ i ∈ antidiagonal n, a i.1 * b i.2

variable {r : ℝ}

namespace Controlled

section
variable [NormedAddCommGroup A] {a : ℕ → A}

lemma mono (ha : Controlled r a) {r'} (hr : 0 < r') (h : r' ≤ r) :
    Controlled r' a :=
  ⟨hr, ha.2.imp fun _ hc ↦ ⟨hc.1, fun n ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h _) (norm_nonneg _)).trans (hc.2 n)⟩⟩

lemma of_bound (hr : 0 < r) {C : ℝ} (h : ∀ n, ‖a n‖ * r ^ n ≤ C) : Controlled r a :=
  ⟨hr, max C 1, lt_max_of_lt_right zero_lt_one, fun n ↦ (h n).trans (le_max_left ..)⟩

lemma image (ha : Controlled r a) {B : Type*} [NormedAddCommGroup B]
    {b : ℕ → B} {L} (hL : 0 ≤ L) (h : ∀ n, ‖b n‖ ≤ L * ‖a n‖) :
    Controlled r b := by
  obtain ⟨hr, C, _, hC⟩ := ha
  apply of_bound hr (C := L*C)
  intro n
  refine (mul_le_mul_of_nonneg_right (h n) (pow_nonneg hr.le n)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n) hL

lemma shift (ha : Controlled r a) (N : ℕ) :
    Controlled r (fun n ↦ a (n+N)) := by
  obtain ⟨hr, C, _, h⟩ := ha
  apply of_bound hr (C := C / r ^ N)
  intro n
  rw [le_div_iff₀ (pow_pos hr _), mul_assoc, ← pow_add]
  exact h _

variable [NormedRing R] [Module R A] [IsBoundedSMul R A]

lemma term {w : A} (hr : 0 < r) {C : ℝ} {n : ℕ} (hw : ‖w‖ * r^n ≤ C)
    {z : R} {s} (hz : ‖z‖ ≤ s) :
    ‖z ^ n • w‖ ≤ (s/r)^n * C := by
  rcases n with _ | n
  · simpa using hw
  refine (norm_smul_le _ _).trans ?_
  have hs := (norm_nonneg _).trans hz
  calc
    _ ≤ s^(n+1) * ‖w‖ := by
      gcongr
      exact (norm_pow_le' _ (Nat.succ_pos _)).trans (pow_le_pow_left₀ (norm_nonneg _) hz _)
    _ = (s/r)^(n+1) * (‖w‖ * r^(n+1)) := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

lemma summableNorm (ha : Controlled r a) {z : R} (hz : ‖z‖ < r) :
    Summable (fun n ↦ ‖z ^ n • a n‖) := by
  obtain ⟨hr, C, _, h⟩ := ha
  exact ((summable_geometric_of_lt_one (by positivity)
    ((div_lt_one hr).mpr hz)).mul_right C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ term hr (h n) le_rfl)

lemma norm_ev_le [IsUltrametricDist A] (hr : 0 < r) {C} (h : ∀ n, ‖a n‖ * r^n ≤ C)
    {z : R} (hz : ‖z‖ ≤ r) :
    ‖ev a z‖ ≤ C :=
  norm_tsum_le_of_forall_le fun n ↦ by simpa [hr.ne'] using term hr (h n) hz

variable [CompleteSpace A]

lemma hasSum (ha : Controlled r a) {z : R} (hz : ‖z‖ < r) :
    HasSum (fun n ↦ z ^ n • a n) (ev a z) :=
  (ha.summableNorm hz).of_norm.hasSum

omit [IsBoundedSMul R A] [CompleteSpace A] in
@[simp]
lemma ev_zero :
    ev a (0 : R) = a 0 := by
  rw [ev, tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn, zero_smul]

lemma continuousAt (ha : Controlled r a) {z : R} (hz : ‖z‖ < r) :
    ContinuousAt (ev a) z := by
  obtain ⟨hr, C, _, h⟩ := ha
  obtain ⟨s, hzs, hs⟩ := exists_between hz
  have s0 := (norm_nonneg z).trans hzs.le
  refine tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hr).mpr hs)).mul_right C)
    (fun n ↦ (tendsto_id.pow n).smul tendsto_const_nhds) ?_
  filter_upwards [(continuous_norm.tendsto z).eventually (ge_mem_nhds hzs)] with w hw
  exact fun n ↦ term hr (h n) hw

lemma remainder (ha : Controlled r a) {z : R} (hz : ‖z‖ < r) (N : ℕ) :
    ev a z - ∑ n ∈ range N, z ^ n • a n = z ^ N • ev (fun n ↦ a (n+N)) z := by
  have h := (hasSum_nat_add_iff' N).mpr (ha.hasSum hz)
  refine h.unique ?_
  simpa only [smul_smul, ← pow_add, add_comm N] using
    (((ha.shift N).hasSum hz).const_smul (z ^ N))

lemma error [IsUltrametricDist A] (ha : Controlled r a) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : R, ‖z‖ < r →
      ‖ev a z - ∑ n ∈ range N, z ^ n • a n‖ ≤ C * ‖z‖ ^ N := by
  obtain ⟨hr, C, hc, h⟩ := ha.shift N
  refine ⟨C, hc, fun z hz ↦ ?_⟩
  rw [ha.remainder hz, mul_comm]
  have H := norm_ev_le hr h hz.le
  rcases N with _ | N
  · simpa using H
  exact (norm_smul_le _ _).trans
    (mul_le_mul (norm_pow_le' _ (Nat.succ_pos _)) H (norm_nonneg _) (by positivity))

lemma ev_map (ha : Controlled r a) {B F : Type*} [NormedAddCommGroup B] [Module R B]
    [FunLike F A B] [AddMonoidHomClass F A B] [MulActionHomClass F R A B]
    (f : F) (hf : Continuous f) {z : R} (hz : ‖z‖ < r) :
    ev (f ∘ a) z = f (ev a z) := by
  apply HasSum.tsum_eq
  simpa only [Function.comp_def, map_smul] using (ha.hasSum hz).map f hf

end

lemma unique {K : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup A] [NormedSpace K A] [CompleteSpace A]
    {a b : ℕ → A} (ha : Controlled r a) (hb : Controlled r b)
    (h : ∀ᶠ z : K in 𝓝 0, ev a z = ev b z) :
    a = b := by
  funext N
  induction N using Nat.strong_induction_on with | h N ih =>
  have hr : ‖(0 : K)‖ < r := by simpa using ha.1
  have ta := ((ha.shift N).continuousAt hr).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(0 : K)}ᶜ))
  have tb := ((hb.shift N).continuousAt hr).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(0 : K)}ᶜ))
  simp only [ev_zero, zero_add] at ta tb
  refine tendsto_nhds_unique ta (tb.congr' ?_)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds
      ((continuous_norm.tendsto 0).eventually (gt_mem_nhds hr))] with z e nz hz
  have ne : z ^ N ≠ 0 := pow_ne_zero _ nz
  apply smul_right_injective _ ne
  beta_reduce
  rw [← ha.remainder hz, ← hb.remainder hz, e]
  exact congrArg (_ - ·) (sum_congr rfl (fun n hn ↦ by rw [ih _ (mem_range.mp hn)]))

variable [NormedRing A] {a b : ℕ → A}

lemma convolution [IsUltrametricDist A] (ha : Controlled r a) (hb : Controlled r b) :
    Controlled r (cauchy a b) := by
  obtain ⟨hr, C, hc, h⟩ := ha
  obtain ⟨-, D, hd, g⟩ := hb
  apply of_bound hr (C := C * D)
  intro n
  rw [← le_div_iff₀ (pow_pos hr _)]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i hi ↦ ?_)
  refine (norm_mul_le _ _).trans ?_
  rw [le_div_iff₀ (pow_pos hr _), ← mem_antidiagonal.mp hi, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h _) (g _) (by positivity) hc.le

lemma ev_mul [CompleteSpace A] [NormedCommRing R] [Algebra R A] [IsBoundedSMul R A]
    (ha : Controlled r a) (hb : Controlled r b) {z : R} (hz : ‖z‖ < r) :
    ev (cauchy a b) z = ev a z * ev b z := by
  refine Eq.trans ?_ (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (ha.summableNorm hz) (hb.summableNorm hz)).symm
  refine tsum_congr fun n ↦ ?_
  rw [cauchy, smul_sum]
  exact sum_congr rfl (fun i hi ↦ by
    rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.mp hi])

end Controlled

end OAI.ArithmeticGeometry.Langlands.Sen.CC
