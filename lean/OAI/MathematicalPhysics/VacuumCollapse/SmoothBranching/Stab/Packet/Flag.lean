module

public import Mathlib.Analysis.Matrix.Normed
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Flag argument for the packet lemma

Hg2.2 and Hg3: row growth / indicial transport. The two applications share a
lower triangular dual return cocycle, over complete rays in the first application,
angles in the second. We don't require a continuous invariant splitting. The diagonal
blocks each obey an exponential estimate (forward for TT, backward for gauge
and the complementary constraint block). It suffices to check the estimates on
fixed points which attract in forward time.

* `FlagCocycle.hyperbolic`: uniform diagonal estimates
* `Escape.escape_form`: a one-step energy test for Hg2.2
* `Recurrence.bound`: reduction to a TT endpoint test for Hg3
* `Recurrence.tendsto_profile`, `Recurrence.clears`: model zoom limit
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Filter Set Matrix
open scoped Topology Matrix.Norms.Elementwise

sb_fix_matrix

variable {I X : Type} [Fintype I] [DecidableEq I] [TopologicalSpace X]

/-- Possibly nonorthogonal splitting. -/
structure Splits (p : Fin 3 → Matrix I I ℂ) : Prop where
  sum : ∑ i, p i = 1
  idem (i : Fin 3) : p i * p i = p i
  cross {i j : Fin 3} : i ≠ j → p i * p j = 0

def Lower (p q : Fin 3 → Matrix I I ℂ) (a : Matrix I I ℂ) : Prop :=
  ∀ ⦃i j : Fin 3⦄, i < j → q i * a * p j = 0

def diagonalPart (p q : Fin 3 → Matrix I I ℂ) (a : Matrix I I ℂ) (i : Fin 3) :
    Matrix I I ℂ :=
  q i * a * p i

/-- Continuous flag cocycle; positive time is towards the future. -/
structure FlagCocycle (I X : Type) [Fintype I] [DecidableEq I] [TopologicalSpace X] where
  f : ℤ → X → X
  a : ℤ → X → Matrix I I ℂ
  p : X → Fin 3 → Matrix I I ℂ
  cf (n) : Continuous (f n)
  ca (n) : Continuous (a n)
  cp (i) : Continuous (fun x => p x i)
  f_zero (x) : f 0 x = x
  f_add (n m x) : f (n + m) x = f n (f m x)
  a_zero (x) : a 0 x = 1
  a_add (n m x) : a (n + m) x = a n (f m x) * a m x
  split (x) : Splits (p x)
  lower (n x) : Lower (p x) (p (f n x)) (a n x)

variable (F : FlagCocycle I X)

/-- Which way each *diagonal block* contracts. -/
def dir (i : Fin 3) (n : ℕ) : ℤ :=
  if i = 1 then n else -n

namespace FlagCocycle

def d (i : Fin 3) (n : ℤ) (x : X) : Matrix I I ℂ :=
  diagonalPart (F.p x) (F.p (F.f n x)) (F.a n x) i

end FlagCocycle

/-! ## Triangular algebra -/

section

variable {p q r : Fin 3 → Matrix I I ℂ} {a b : Matrix I I ℂ} {i : Fin 3}

lemma Splits.decomp (h : Splits p) (v : I → ℂ) : ∑ i, p i *ᵥ v = v := by
  rw [← sum_mulVec, h.sum, one_mulVec]

lemma Splits.first (h : Splits p) {v : I → ℂ} (hv : v ≠ 0) :
    ∃ i, p i *ᵥ v ≠ 0 ∧ ∀ j < i, p j *ᵥ v = 0 := by
  classical
  let s := Finset.univ.filter fun i => p i *ᵥ v ≠ 0
  have key (i) : i ∈ s ↔ p i *ᵥ v ≠ 0 :=
    Finset.mem_filter.trans (and_iff_right <| Finset.mem_univ _)
  have : s.Nonempty := by
    by_contra hempty
    apply hv
    rw [← h.decomp v]
    exact Finset.sum_eq_zero fun i _ => not_ne_iff.mp fun hn =>
      hempty ⟨i, (key i).mpr hn⟩
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image id this
  exact ⟨i, (key i).mp hi, fun j hj => not_ne_iff.mp fun hn =>
    hj.not_ge (hmin j <| (key j).mpr hn)⟩

lemma Splits.insert (h : Splits p) (a b : Matrix I I ℂ) :
    a * b = ∑ j, a * p j * b := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, h.sum, mul_one]

lemma Lower.select (ha : Lower q r a) (hb : Lower p q b) (hq : Splits q)
    {k : Fin 3} (hik : i ≤ k) :
    r i * (a * b) * p k = (r i * a * q i) * (q i * b * p k) := by
  rw [← mul_assoc (r _), mul_assoc _ b, hq.insert]
  calc
    _ = r i * a * q i * (b * p k) := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      intro j _ h
      rcases lt_or_gt_of_ne h with hj | hj
      · rw [mul_assoc _ (q j), ← mul_assoc (q _), hb (hj.trans_le hik), mul_zero]
      · rw [ha hj, zero_mul]
    _ = _ := by rw [mul_assoc (q i), ← mul_assoc _ (q i), mul_assoc _ (q i) (q i), hq.idem]

lemma Lower.mul (ha : Lower q r a) (hb : Lower p q b) (hq : Splits q) :
    Lower p r (a * b) := by
  intro i j hij
  rw [ha.select hb hq hij.le, hb hij, mul_zero]

lemma Lower.diag (ha : Lower q r a) (hb : Lower p q b) (hq : Splits q) (i) :
    diagonalPart p r (a * b) i = diagonalPart q r a i * diagonalPart p q b i :=
  ha.select hb hq le_rfl

lemma Lower.entry (ha : Lower p q a) (hp : Splits p) (v : I → ℂ) (i) :
    q i *ᵥ a *ᵥ v = diagonalPart p q a i *ᵥ v
      + ∑ j ∈ Finset.Iio i, (q i * a) *ᵥ p j *ᵥ v := by
  calc
    _ = ∑ j, (q i * a) *ᵥ p j *ᵥ v := by
      rw [mulVec_mulVec, ← mulVec_sum, hp.decomp]
    _ = ∑ j ∈ insert i (Finset.Iio i), (q i * a) *ᵥ p j *ᵥ v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj
      rw [Finset.mem_insert, Finset.mem_Iio, ← le_iff_eq_or_lt, not_le] at hj
      rw [mulVec_mulVec, ha hj, zero_mulVec]
    _ = _ := by
      rw [Finset.sum_insert (show i ∉ Finset.Iio i from
        fun h => lt_irrefl i (Finset.mem_Iio.mp h)), mulVec_mulVec]
      rfl

lemma Lower.leading (ha : Lower p q a) (hp : Splits p) {v : I → ℂ}
    (hv : ∀ j < i, p j *ᵥ v = 0) :
    q i *ᵥ a *ᵥ v = diagonalPart p q a i *ᵥ v := by
  rw [ha.entry hp, Finset.sum_eq_zero, add_zero]
  intro j hj
  rw [hv j (Finset.mem_Iio.mp hj), mulVec_zero]

lemma diagonalPart_proj (hp : Splits p) (q a i) :
    diagonalPart p q a i * p i = diagonalPart p q a i := by
  unfold diagonalPart
  rw [mul_assoc, hp.idem]

end

namespace FlagCocycle

lemma cancel (n x) : F.f (-n) (F.f n x) = x := by
  rw [← F.f_add, neg_add_cancel, F.f_zero]

lemma cancel' (n x) : F.f n (F.f (-n) x) = x := by
  rw [← F.f_add, add_neg_cancel, F.f_zero]

lemma d_zero (i x) : F.d i 0 x = F.p x i := by
  unfold d diagonalPart
  rw [F.f_zero, F.a_zero, mul_one, (F.split x).idem]

lemma d_add (i n m x) :
    F.d i (n + m) x = F.d i n (F.f m x) * F.d i m x := by
  unfold d
  rw [F.f_add, F.a_add]
  exact (F.lower n _).diag (F.lower m x) (F.split _) _

lemma d_proj (i n x) : F.d i n x * F.p x i = F.d i n x :=
  diagonalPart_proj (F.split x) _ _ _

lemma cd (i n) : Continuous (F.d i n) :=
  (((F.cp i).comp (F.cf n)).mul (F.ca n)).mul (F.cp i)

lemma leading {v : I → ℂ} {x i} (hv : ∀ j < i, F.p x j *ᵥ v = 0) (n) :
    F.d i (-n) (F.f n x) *ᵥ F.a n x *ᵥ v = F.p x i *ᵥ v := by
  rw [← F.d_proj, ← mulVec_mulVec, (F.lower n x).leading (F.split _) hv]
  change F.d _ _ _ *ᵥ F.d i n x *ᵥ v = _
  rw [mulVec_mulVec, ← F.d_add, neg_add_cancel, F.d_zero]

end FlagCocycle

/-! ## Submultiplicative score -/

/-- Uniform block contraction by testing only forward limit points. In particular,
`g n x` can measure an *inverse* product, back from `f n x` to `x`. -/
theorem uniform_decay [CompactSpace X] (f : ℕ → X → X) (g : ℕ → X → ℝ)
    (hg : ∀ n, Continuous (g n)) (h0 : ∀ n x, 0 ≤ g n x)
    (hm : ∀ n m x, g (n + m) x ≤ g n (f m x) * g m x)
    (hf : ∀ x, ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) ∧
      Tendsto (fun n => g n y) atTop (𝓝 0)) :
    ∃ C, 0 ≤ C ∧ ∃ r ∈ Ioo (0 : ℝ) 1, ∀ n x, g n x ≤ C * r ^ n := by
  let h : ℝ := 1 / 2
  have hp : 0 < h := one_half_pos
  let U (n : ℕ) := {x | g (n+1) x < h}
  have cover : univ ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨y, hx, hy⟩ := hf x
    obtain ⟨k, hk⟩ := (hy.eventually_lt_const hp).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (((hg k).tendsto y).comp hx).eventually_lt_const hk
    have bound (m : ℕ) : g (k*m+N+1) x ≤ h^m * g (N+1) x := by
      induction m with
      | zero => rw [mul_zero, zero_add, pow_zero, one_mul]
      | succ m ih =>
        rw [mul_add, mul_one, add_comm _ k, add_assoc k, add_assoc k, pow_succ', mul_assoc]
        exact (hm ..).trans (mul_le_mul (hN _ (by omega)).le ih (h0 ..) hp.le)
    have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le one_half_lt_one).mul_const
      (g (N+1) x)
    rw [zero_mul] at tend
    obtain ⟨m, hm⟩ := (tend.eventually_lt_const hp).exists
    exact mem_iUnion.mpr ⟨_, (bound m).trans_lt hm⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isOpen_lt (hg _) continuous_const) cover
  obtain ⟨N, hN⟩ := s.exists_le
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ n ∈ s, h < r ^ (n+1) := by
    apply Eventually.exists (f := 𝓝[<] (1 : ℝ))
    apply Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
    exact s.eventually_all.mpr fun n _ =>
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow (n+1)).eventually_const_lt
        (by rw [one_pow]; exact one_half_lt_one)
  have short : Continuous (fun x => ∑ n ∈ Finset.Iic N, g n x / r^n) :=
    continuous_finsetSum _ fun n _ => (hg n).div_const _
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image short.continuousOn
  refine ⟨max C 0, le_max_right .., r, hr, fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x
    by_cases hshort : n ≤ N
    · rw [← div_le_iff₀ (pow_pos hr.1 n)]
      refine le_trans ?_ ((hC (mem_image_of_mem _ <| mem_univ x)).trans (le_max_left ..))
      exact Finset.single_le_sum (f := fun m => g m x / r^m)
        (fun m _ => div_nonneg (h0 ..) (pow_nonneg hr.1.le m))
        (Finset.mem_Iic.mpr hshort)
    obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp (hs <| mem_univ x)
    have hk' := hN k hk
    let m := n - (k+1)
    rw [show n = m + (k+1) by omega, pow_add, ← mul_assoc]
    exact (hm ..).trans (mul_le_mul (ih m (by omega) _)
      (le_trans (le_of_lt hx) (hr' k hk).le) (h0 ..)
      (mul_nonneg (le_max_right ..) (pow_nonneg hr.1.le m)))

/-! ### A submultiplicative norm (scaled elementwise) -/

section
omit [DecidableEq I]

def matFactor (I : Type) [Fintype I] : ℝ := Fintype.card I + 1

def matSize (a : Matrix I I ℂ) : ℝ := matFactor I * ‖a‖

lemma matFactor_ge (I : Type) [Fintype I] : 1 ≤ matFactor I :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

lemma matFactor_nonneg (I : Type) [Fintype I] : 0 ≤ matFactor I :=
  zero_le_one.trans (matFactor_ge I)

lemma matSize_nonneg (a : Matrix I I ℂ) : 0 ≤ matSize a :=
  mul_nonneg (matFactor_nonneg _) (norm_nonneg _)

lemma norm_le_matSize (a : Matrix I I ℂ) : ‖a‖ ≤ matSize a :=
  le_mul_of_one_le_left (norm_nonneg _) (matFactor_ge _)

lemma matSize_continuous : Continuous (matSize (I := I)) :=
  continuous_const.mul continuous_norm

lemma vec_le (a : Matrix I I ℂ) (v : I → ℂ) :
    ‖a *ᵥ v‖ ≤ matSize a * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (matSize_nonneg _) (norm_nonneg _))).mpr fun i => ?_
  calc
    _ ≤ ∑ _ : I, ‖a‖ * ‖v‖ := norm_sum_le_of_le _ fun j _ =>
      (norm_mul_le ..).trans (mul_le_mul a.norm_entry_le_entrywise_sup_norm
        (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, matSize, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

lemma mat_mul_le (a b : Matrix I I ℂ) :
    ‖a * b‖ ≤ matSize a * ‖b‖ := by
  refine (Matrix.norm_le_iff (mul_nonneg (matSize_nonneg _) (norm_nonneg _))).mpr fun i j => ?_
  let v k := b k j
  have hv : ‖v‖ ≤ ‖b‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => b.norm_entry_le_entrywise_sup_norm
  exact (norm_le_pi_norm (a *ᵥ v) i).trans <| (vec_le ..).trans <|
    mul_le_mul_of_nonneg_left hv (matSize_nonneg _)

lemma matSize_bounded [CompactSpace X] {M : X → Matrix I I ℂ}
    (h : Continuous M) : ∃ C, 0 ≤ C ∧ ∀ x, matSize (M x) ≤ C := by
  obtain ⟨C, hc⟩ := isCompact_univ.bddAbove_image (matSize_continuous.comp h).continuousOn
  exact ⟨_, le_max_right C 0, fun x => le_trans (hc ⟨x, trivial, rfl⟩) (le_max_left ..)⟩

lemma matSize_mul (a b : Matrix I I ℂ) :
    matSize (a * b) ≤ matSize a * matSize b := by
  change matFactor I * _ ≤ matSize a * (matFactor I * ‖b‖)
  rw [mul_left_comm (matSize a)]
  exact mul_le_mul_of_nonneg_left (mat_mul_le ..) (matFactor_nonneg _)

end

/-! ## Hyperbolicity -/

namespace FlagCocycle

def Hyperbolic : Prop :=
  ∀ i, ∃ (C : ℝ), 0 ≤ C ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
    ∀ n x, matSize (F.d i (dir i n) x) ≤ C * r ^ n

theorem hyperbolic [CompactSpace X] (hf : ∀ x, ∃ y,
    Tendsto (fun n : ℕ => F.f n x) atTop (𝓝 y) ∧
    (∀ n, F.f n y = y) ∧
    ∀ i, Tendsto (fun n => F.d i (dir i n) y) atTop (𝓝 0)) :
    F.Hyperbolic := by
  intro i
  let base (n : ℕ) := if i = 1 then (0 : ℤ) else n
  let g (n : ℕ) (x : X) := matSize (F.d i (dir i n) (F.f (base n) x))
  have cg (n) : Continuous (g n) :=
    matSize_continuous.comp ((F.cd ..).comp (F.cf _))
  have hm (n m : ℕ) (x) : g (n+m) x ≤ g n (F.f m x) * g m x := by
    by_cases hi : i = 1
    · simp only [g, base, dir, ite_eq_left hi, F.f_zero, Nat.cast_add, F.d_add]
      exact matSize_mul ..
    simp only [g, base, dir, ite_eq_right hi, Nat.cast_add]
    rw [neg_add_rev, F.f_add, F.d_add, F.cancel, mul_comm]
    exact matSize_mul ..
  have goals (x) : ∃ y, Tendsto (fun n : ℕ => F.f n x) atTop (𝓝 y) ∧
      Tendsto (fun n => g n y) atTop (𝓝 0) := by
    obtain ⟨y, hy, he, ht⟩ := hf x
    refine ⟨y, hy, ?_⟩
    simp only [g, he, matSize]
    simpa only [norm_zero, mul_zero] using (ht i).norm.const_mul (matFactor I)
  obtain ⟨C, hC, r, hr, h⟩ := uniform_decay (fun n => F.f n) g cg
    (fun _ _ => matSize_nonneg _) hm goals
  refine ⟨C, hC, r, hr, fun n x => ?_⟩
  simpa only [g, F.cancel'] using h n (F.f (-(base n)) x)

/-- Along some (positive or negative) times the growth beats any given multiple of linear. -/
theorem Hyperbolic.growth {F : FlagCocycle I X} (h : F.Hyperbolic)
    (x) {v : I → ℂ} (hv : v ≠ 0) (L : ℝ) :
    ∃ m : ℤ, L * (m.natAbs + 2 : ℝ) < ‖F.a m x *ᵥ v‖ := by
  by_contra! hn
  obtain ⟨i, hi, he⟩ := (F.split x).first hv
  obtain ⟨C, hC, r, hr, hd⟩ := h i
  have tend : Tendsto (fun n : ℕ => C * r ^ n * (L * (n + 2 : ℝ))) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hr.1.le hr.2).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul 2)).const_mul (C * L)
    rw [mul_zero, add_zero, mul_zero] at ht
    exact ht.congr fun n => by ring
  obtain ⟨n, hn'⟩ := (tend.eventually_lt_const (norm_pos_iff.mpr hi)).exists
  let m := -(dir i n)
  have hm : m.natAbs = n := by
    unfold m dir
    split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
  apply hn'.not_ge
  rw [← F.leading he m]
  refine (vec_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (mul_nonneg hC <|
    pow_nonneg hr.1.le n))
  · rw [show -m = dir i n by exact neg_neg _]
    exact hd ..
  · simpa only [hm] using hn m

end FlagCocycle

/-! ## An escape form at the seam

We reduce the rough estimate to ordinary symbol inequalities by one indefinite
quadratic energy test. This avoids a defect measure formalism. Summing finitely
many weighted pullbacks of positive tests at past and future seams gives a form
bounded below everywhere, by the preceding growth lemma on trapped rays (and
an exterior mask on other rays). Thus there is an observable whose increment over
one step is positive modulo the mask.
-/

section
omit [DecidableEq I]

def qform (v : I → ℂ) : Matrix I I ℂ →ₗ[ℝ] ℝ where
  toFun M := (star v ⬝ᵥ (M *ᵥ v)).re
  map_add' _ _ := by rw [add_mulVec, dotProduct_add, Complex.add_re]
  map_smul' _ _ := by rw [smul_mulVec, dotProduct_smul, Complex.smul_re]; rfl

lemma qform_apply (v : I → ℂ) (M : Matrix I I ℂ) :
    qform v M = (star v ⬝ᵥ (M *ᵥ v)).re := rfl

lemma qform_congr (v : I → ℂ) (M A : Matrix I I ℂ) :
    qform v (Aᴴ * M * A) = qform (A *ᵥ v) M := by
  rw [qform_apply, qform_apply]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

lemma qform_scale (r : ℝ) (v : I → ℂ) (M : Matrix I I ℂ) :
    qform (r • v) M = r^2 * qform v M := by
  rw [qform_apply, qform_apply]
  rw [star_smul, star_trivial, smul_dotProduct, mulVec_smul, dotProduct_smul, ← mul_smul, sq,
    Complex.smul_re, smul_eq_mul]

end

lemma qform_one (v : I → ℂ) : qform v 1 = ∑ i, ‖v i‖^2 := by
  simp only [qform_apply, one_mulVec, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]

lemma qform_nonneg (v : I → ℂ) : 0 ≤ qform v 1 := by
  rw [qform_one]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma qform_ge (v : I → ℂ) : ‖v‖^2 ≤ qform v 1 := by
  rw [← Real.le_sqrt (norm_nonneg _) (qform_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Real.le_sqrt (norm_nonneg _) (qform_nonneg _), qform_one]
  exact Finset.single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

lemma qform_continuous : Continuous (fun v : I → ℂ => qform v 1) := by
  simp_rw [qform_one]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

omit [DecidableEq I] [TopologicalSpace X] in
def pullForm (g : X → X) (b : X → Matrix I I ℂ) :
    (X → Matrix I I ℂ) →ₗ[ℝ] (X → Matrix I I ℂ) where
  toFun h x := (b x)ᴴ * h (g x) * b x
  map_add' _ _ := funext fun _ => by rw [Pi.add_apply, mul_add, add_mul, Pi.add_apply]
  map_smul' _ _ := funext fun _ => by rw [Pi.smul_apply, mul_smul_comm, smul_mul_assoc]; rfl

structure Escape (I X : Type) [Fintype I] [DecidableEq I] [TopologicalSpace X] where
  K : Set X
  f : ℤ → X → X
  a : ℤ → X → Matrix I I ℂ
  mask : X → ℝ
  compact : IsCompact K
  f_zero {x} : x ∈ K → f 0 x = x
  a_zero {x} : x ∈ K → a 0 x = 1
  f_add {x} : x ∈ K → ∀ n m, f (n+m) x = f n (f m x)
  a_add {x} : x ∈ K → ∀ n m, a (n+m) x = a n (f m x) * a m x
  ca (n) : ContinuousOn (a n) K
  cm (n) : ContinuousOn (mask ∘ f n) K
  nonneg (x) : 0 ≤ mask x
  growth {x} : x ∈ K → (∀ n, mask (f n x) = 0) →
    ∀ v : I → ℂ, v ≠ 0 → ∀ L : ℝ, ∃ n : ℤ, L * (n.natAbs + 2 : ℝ) < ‖a n x *ᵥ v‖

namespace Escape

variable (E : Escape I X)

def pull (n : ℤ) := pullForm (E.f n) (E.a n)

lemma pull_apply (n h x) :
    E.pull n h x = (E.a n x)ᴴ * h (E.f n x) * E.a n x := rfl

lemma pull_zero (h) {x} (hx : x ∈ E.K) : E.pull 0 h x = h x := by
  rw [pull_apply, E.a_zero hx, E.f_zero hx, conjTranspose_one, one_mul, mul_one]

lemma pull_add (h) {x} (hx : x ∈ E.K) (n m) :
    E.pull m (E.pull n h) x = E.pull (n + m) h x := by
  simp only [pull_apply, E.a_add hx, E.f_add hx, conjTranspose_mul, mul_assoc]

/-- Telescope an arbitrary pullback difference into a one-step increment. -/
lemma telescope {S : Submodule ℝ (X → Matrix I I ℂ)} {h}
    (hh : ∀ n, E.pull n h ∈ S) (n : ℤ) :
    ∃ b ∈ S, ∀ x ∈ E.K, E.pull 1 b x - b x = E.pull n h x - h x := by
  induction n using Int.induction_on with
  | zero =>
    refine ⟨0, S.zero_mem, fun x hx => ?_⟩
    rw [map_zero, E.pull_zero _ hx, sub_self, sub_self]
  | succ i ih =>
    obtain ⟨b, hb, he⟩ := ih
    refine ⟨E.pull i h + b, S.add_mem (hh _) hb, fun x hx => ?_⟩
    rw [map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm,
      he x hx, E.pull_add _ hx, sub_add_sub_cancel]
  | pred i ih =>
    obtain ⟨b, hb, he⟩ := ih
    refine ⟨b - E.pull (-i-1) h, S.sub_mem hb (hh _), fun x hx => ?_⟩
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm,
      he x hx, E.pull_add _ hx, sub_add_cancel, sub_sub_sub_cancel_left]

private def weight (n : ℤ) : ℝ := 1 / (n.natAbs + 2 : ℝ)^2

private lemma weight_pos (n) : 0 < weight n := by unfold weight; positivity

private lemma summable_weight : Summable weight := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr
    (show (1:ℕ) < 2 from by decide))
  simp only [Nat.cast_add, Nat.cast_ofNat] at h
  simpa only [summable_int_iff_summable_nat_and_neg, weight,
    Int.natAbs_neg, Int.natAbs_natCast, and_self] using h

private def seed (C : ℝ) (x : X) : Matrix I I ℂ :=
  (1 + C * E.mask x) • 1

private def term (C : ℝ) (n : ℤ) (x : X) (v : I → ℂ) : ℝ :=
  weight n * qform v (E.pull n (E.seed C) x)

private lemma term_eq (C n x v) :
    E.term C n x v = weight n * ((1 + C * E.mask (E.f n x)) * qform (E.a n x *ᵥ v) 1) := by
  rw [term, E.pull_apply, qform_congr, seed, map_smul, smul_eq_mul]

private lemma term_nonneg {C} (hc : 0 ≤ C) (n x v) : 0 ≤ E.term C n x v := by
  rw [term_eq]
  exact mul_nonneg (weight_pos _).le (mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg hc (E.nonneg _))) (qform_nonneg _))
private lemma term_mono {C D} (h : C ≤ D) (n x v) :
    E.term C n x v ≤ E.term D n x v := by
  rw [term_eq, term_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (E.nonneg _))) (qform_nonneg _))
    (weight_pos _).le

private lemma point {x v L} (hx : x ∈ E.K) (hv : v ≠ 0) (hL : 0 ≤ L) :
    ∃ n : ℤ, ∃ C : ℕ, L < E.term C n x v := by
  by_cases hx' : ∀ n, E.mask (E.f n x) = 0
  · obtain ⟨n, hn⟩ := E.growth hx hx' v hv (Real.sqrt L)
    refine ⟨n, 0, ?_⟩
    rw [E.term_eq, hx', mul_zero, add_zero, one_mul, weight,
      div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)]
    have h := pow_lt_pow_left₀ hn (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hL] at h
    exact h.trans_le (qform_ge _)
  obtain ⟨n, hn⟩ := not_forall.mp hx'
  have q : 0 < qform (E.a n x *ᵥ v) 1 := by
    refine (qform_ge _).trans_lt' (pow_pos (norm_pos_iff.mpr ?_) _)
    intro hz
    apply hv
    rw [← one_mulVec v, ← E.a_zero hx, ← neg_add_cancel n, E.a_add hx, ← mulVec_mulVec,
      hz, mulVec_zero]
  obtain ⟨C, hc⟩ := Archimedean.arch L (mul_pos (weight_pos n)
    (mul_pos ((E.nonneg _).lt_of_ne (Ne.symm hn)) q))
  refine ⟨n, C, hc.trans_lt ?_⟩
  rw [term_eq, nsmul_eq_mul, mul_left_comm (C : ℝ), ← mul_assoc (C : ℝ)]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (lt_add_of_pos_left _ one_pos) q) (weight_pos _)

private lemma uniform {L : ℝ} (hL : 0 ≤ L) :
    ∃ C, 0 ≤ C ∧ ∃ s : Finset ℤ, ∀ x ∈ E.K,
      ∀ v ∈ Metric.sphere 0 1, L * qform v 1 ≤ ∑ n ∈ s, E.term C n x v := by
  let U (p : ℤ × ℕ) : Set (E.K × (I → ℂ)) :=
    {z | L * qform z.2 1 < E.term p.2 p.1 z.1.val z.2}
  have hu (p) : IsOpen (U p) := by
    refine isOpen_lt (continuous_const.mul (qform_continuous.comp continuous_snd)) ?_
    simp_rw [term_eq]
    exact continuous_const.mul ((continuous_const.add (continuous_const.mul
      ((E.cm _).domRestrict.comp continuous_fst))).mul (qform_continuous.comp
        (((E.ca _).domRestrict.comp continuous_fst).matrix_mulVec continuous_snd)))
  have hc : univ ×ˢ Metric.sphere 0 1 ⊆ ⋃ p, U p := by
    rintro ⟨⟨x, hx⟩, v⟩ ⟨-, hv⟩
    change dist v 0 = 1 at hv
    obtain ⟨n, C, h⟩ := E.point hx
      (dist_pos.mp (hv.symm ▸ one_pos) : v ≠ 0) (mul_nonneg hL (qform_nonneg v))
    exact mem_iUnion.mpr ⟨(n, C), h⟩
  let := isCompact_iff_compactSpace.mp E.compact
  obtain ⟨s, hs⟩ := (isCompact_univ.prod (isCompact_sphere ..)).elim_finite_subcover U hu hc
  obtain ⟨C, hC⟩ := (s.image Prod.snd).exists_le
  refine ⟨C, Nat.cast_nonneg _, s.image Prod.fst, fun x hx v hv => ?_⟩
  obtain ⟨p, hp, h⟩ := mem_iUnion₂.mp (hs (show (⟨x, hx⟩, v) ∈ _ from ⟨trivial, hv⟩))
  calc
    _ ≤ E.term p.2 p.1 x v := le_of_lt h
    _ ≤ E.term C p.1 x v :=
      E.term_mono (Nat.cast_le.mpr (hC _ (Finset.mem_image_of_mem _ hp))) ..
    _ ≤ _ := Finset.single_le_sum (f := fun n => E.term C n x v)
      (fun _ _ => E.term_nonneg (Nat.cast_nonneg _) ..) (Finset.mem_image_of_mem _ hp)

omit [DecidableEq I] in
private lemma all_of_sphere {M : Matrix I I ℂ}
    (h : ∀ v ∈ Metric.sphere 0 1, qform v M ≤ 0) (v) : qform v M ≤ 0 := by
  by_cases hv : v = 0
  · rw [hv, qform_apply, mulVec_zero, dotProduct_zero, Complex.zero_re]
  have hp := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  rw [show v = ‖v‖ • u from (smul_inv_smul₀ hp.ne' _).symm, qform_scale]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h u hu)

/-- Escape form in any submodule containing the pullbacks of scalar tests. Use the
submodule of sufficiently regular homogeneous symbols. -/
theorem escape_form (S : Submodule ℝ (X → Matrix I I ℂ))
    (hS : ∀ (C : ℝ) n, E.pull n (fun x => (1 + C * E.mask x) • 1) ∈ S) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ b ∈ S, ∀ x ∈ E.K, ∀ v,
      qform v (1 - (E.pull 1 b x - b x + (c * E.mask x) • 1)) ≤ 0 := by
  let W := ∑' n, weight n
  have hW : 0 ≤ W := tsum_nonneg fun n => (weight_pos n).le
  obtain ⟨C, hC, s, hs⟩ := E.uniform (add_nonneg zero_le_one hW)
  choose b hb he using E.telescope (h := E.seed C) (hS C)
  let w := ∑ n ∈ s, weight n
  have hw : 0 ≤ w := Finset.sum_nonneg fun n _ => (weight_pos n).le
  have hw' : w ≤ W := summable_weight.sum_le_tsum _ fun n _ => (weight_pos n).le
  let B := ∑ n ∈ s, weight n • b n
  refine ⟨w * C, mul_nonneg hw hC, B, S.sum_mem fun n _ => S.smul_mem _ (hb n),
    fun x hx => all_of_sphere fun v hv => ?_⟩
  have step : E.pull 1 B x - B x =
      (∑ n ∈ s, weight n • E.pull n (E.seed C) x) - w • E.seed C x := by
    unfold B w
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_smul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, he n x hx, smul_sub]
  have ge : (1 + w) * qform v 1 ≤ qform v
      (∑ n ∈ s, weight n • E.pull n (E.seed C) x) := by
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hw') (qform_nonneg v)) ?_
    simpa only [map_sum, map_smul, smul_eq_mul, term] using hs x hx v hv
  rw [step, map_sub, map_add, map_sub, map_smul, map_smul]
  rw [show E.seed C x = (1 + C * E.mask x) • 1 from rfl, map_smul]
  simp only [smul_eq_mul]
  linarith only [ge]

end Escape

/-! ## Model recurrence

Here `X` consists of angles. `a` already incorporates scalar factors (including
unit phases); `r` is the scaling on the normal variable, expanding in positive
time. `w` lives off the horizon; we assign it the value zero on the horizon.
-/

structure Recurrence (F : FlagCocycle I X) where
  r : ℤ → X → ℝ
  w : X → ℝ → I → ℂ
  hyp : F.Hyperbolic
  cr (n) : Continuous (r n)
  r_pos (n x) : 0 < r n x
  r_zero (x) : r 0 x = 1
  r_add (n m x) : r (n+m) x = r n (F.f m x) * r m x
  expand (x) : Tendsto (fun n : ℕ => r n x) atTop atTop
  cw (x b) : b ≠ 0 → ContinuousAt (fun z : X × ℝ => w z.1 z.2) (x,b)
  zero (x) : w x 0 = 0
  far : ∃ C, ∀ x b, C ≤ |b| → w x b = 0
  step : ∃ C, ∀ x b, ‖w (F.f 1 x) (r 1 x * b) - F.a 1 x *ᵥ w x b‖ ≤ C

namespace Recurrence

variable {F} (R : Recurrence F)

def BlockBound (i : Fin 3) : Prop :=
  ∃ C, ∀ x b, ‖F.p x i *ᵥ R.w x b‖ ≤ C

def endpoint (i : Fin 3) (n : ℤ) (x : X) (b : ℝ) : I → ℂ :=
  F.d i (-n) (F.f n x) *ᵥ R.w (F.f n x) (R.r n x * b)

lemma r_cancel (n x b) : R.r (-n) (F.f n x) * (R.r n x * b) = b := by
  rw [← mul_assoc, ← R.r_add, neg_add_cancel, R.r_zero, one_mul]

lemma r_cancel' (n x b) : R.r n (F.f (-n) x) * (R.r (-n) x * b) = b := by
  rw [← mul_assoc, ← R.r_add, add_neg_cancel, R.r_zero, one_mul]

lemma endpoint_zero (i x b) : R.endpoint i 0 x b = F.p x i *ᵥ R.w x b := by
  rw [endpoint, neg_zero, F.d_zero, F.f_zero, R.r_zero, one_mul]

lemma endpoint_future (i x b) :
    ∀ᶠ n : ℕ in atTop, R.endpoint i n x b = 0 := by
  by_cases hb : b = 0
  · exact Eventually.of_forall fun _ => by
      rw [endpoint, hb, mul_zero, R.zero, mulVec_zero]
  obtain ⟨C, hC⟩ := R.far
  refine ((R.expand x).eventually (eventually_ge_atTop (C / |b|))).mono fun n hn => ?_
  rw [endpoint, hC, mulVec_zero]
  rw [abs_mul, abs_of_pos (R.r_pos ..)]
  exact (div_le_iff₀ (abs_pos.mpr hb)).mp hn

variable [CompactSpace X]

lemma back :
    ∃ C, ∀ x b, ‖R.w (F.f (-1) x) (R.r (-1) x * b) - F.a (-1) x *ᵥ R.w x b‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := matSize_bounded (F.ca (-1))
  obtain ⟨C, hc⟩ := R.step
  refine ⟨A * C, fun x b => ?_⟩
  have hs := hc (F.f (-1) x) (R.r (-1) x * b)
  rw [R.r_cancel', F.cancel', norm_sub_rev] at hs
  have hid : F.a (-1) x * F.a 1 (F.f (-1) x) = 1 := by
    simpa only [neg_add_cancel, F.a_zero, F.cancel'] using (F.a_add (-1) 1 (F.f (-1) x)).symm
  rw [← one_mulVec (R.w _ _), ← hid, ← mulVec_mulVec, ← mulVec_sub]
  exact (vec_le ..).trans (mul_le_mul (ha x) hs (norm_nonneg _) hA)

private lemma defect {i} (h : ∀ j < i, R.BlockBound j)
    {k} (hk : k = 1 ∨ k = -1) :
    ∃ C, ∀ x b, ‖F.p (F.f k x) i *ᵥ R.w (F.f k x) (R.r k x * b) -
      F.d i k x *ᵥ R.w x b‖ ≤ C := by
  have hstep : ∃ C, ∀ x b, ‖R.w (F.f k x) (R.r k x * b) - F.a k x *ᵥ R.w x b‖ ≤ C := by
    rcases hk with rfl | rfl
    · exact R.step
    · exact R.back
  obtain ⟨C, hc⟩ := hstep
  obtain ⟨P, hP, hp⟩ := matSize_bounded (F.cp i)
  obtain ⟨A, hA, ha⟩ := matSize_bounded
    (((F.cp i).comp (F.cf k)).mul (F.ca k))
  have he (j) : ∃ B, ∀ (_ : j < i) x b, ‖F.p x j *ᵥ R.w x b‖ ≤ B := by
    by_cases hj : j < i
    · obtain ⟨B, hB⟩ := h j hj
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun hz => (hj hz).elim⟩
  choose B hB using he
  refine ⟨P * C + ∑ j ∈ Finset.Iio i, A * B j, fun x b => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (F.p (F.f k x) i *ᵥ F.a k x *ᵥ R.w x b) _).trans (add_le_add ?_ ?_)
  · rw [← mulVec_sub]
    exact (vec_le ..).trans (mul_le_mul (hp _) (hc x b) (norm_nonneg _) hP)
  rw [(F.lower k x).entry (F.split _), FlagCocycle.d, add_sub_cancel_left]
  refine norm_sum_le_of_le _ fun j hj => ?_
  exact (vec_le ..).trans (mul_le_mul (ha x) (hB j (Finset.mem_Iio.mp hj) x b)
    (norm_nonneg _) hA)

omit [CompactSpace X] in
private lemma increment (i k n x b) :
    R.endpoint i (k+n) x b - R.endpoint i n x b =
    F.d i (-(k+n)) (F.f (k+n) x) *ᵥ
      (F.p (F.f k (F.f n x)) i *ᵥ
        R.w (F.f k (F.f n x)) (R.r k (F.f n x) * (R.r n x * b))
      - F.d i k (F.f n x) *ᵥ R.w (F.f n x) (R.r n x * b)) := by
  rw [endpoint, endpoint, F.f_add, R.r_add, mul_assoc, mulVec_sub,
    mulVec_mulVec, F.d_proj, mulVec_mulVec, ← F.d_add, neg_add_rev, neg_add_cancel_right]

private lemma endpoint_bound {i} (h : ∀ j < i, R.BlockBound j) :
    ∃ C, ∀ x b n, ‖F.p x i *ᵥ R.w x b - R.endpoint i (-dir i n) x b‖ ≤ C := by
  let k := -dir i 1
  have hk : k = 1 ∨ k = -1 := by unfold k dir; split <;> decide
  have hs (n) : -dir i (n+1) = k + -dir i n := by unfold k dir; split <;> omega
  obtain ⟨D, hd⟩ := R.defect h hk
  obtain ⟨C, hC, r, hr, he⟩ := R.hyp i
  let g (m : ℕ) := C * r^(m+1) * max D 0
  have gs : Summable g := (((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one hr.1.le hr.2)).mul_left C).mul_right _
  have g0 (m) : 0 ≤ g m :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hr.1.le _)) (le_max_right ..)
  refine ⟨∑' m, g m, fun x b n => ?_⟩
  let seq (m : ℕ) := R.endpoint i (-dir i m) x b
  have hz : F.p x i *ᵥ R.w x b = seq 0 := by
    rw [← R.endpoint_zero]
    unfold seq
    rw [show -dir i 0 = 0 by unfold dir; split <;> decide]
  rw [hz]
  change ‖seq 0 - seq n‖ ≤ _
  rw [norm_sub_rev, ← Finset.sum_range_sub seq]
  refine le_trans ?_ (gs.sum_le_tsum (Finset.range n) fun m _ => g0 m)
  refine norm_sum_le_of_le _ fun m _ => ?_
  unfold seq
  rw [hs, R.increment, ← hs, neg_neg]
  exact (vec_le ..).trans (mul_le_mul (he _ _)
    ((hd ..).trans (le_max_left ..)) (norm_nonneg _)
    (mul_nonneg hC (pow_nonneg hr.1.le _)))

private lemma fast {i} (hi : i ≠ 1) (h : ∀ j < i, R.BlockBound j) :
    R.BlockBound i := by
  obtain ⟨C, hc⟩ := R.endpoint_bound h
  refine ⟨C, fun x b => ?_⟩
  obtain ⟨n, hn⟩ := (R.endpoint_future i x b).exists
  simpa only [dir, ite_eq_right hi, neg_neg, hn, sub_zero] using hc x b n

theorem gauge_bound : R.BlockBound 0 :=
  R.fast (by decide) (fun _ h => (not_lt_of_ge (Fin.zero_le _) h).elim)

/-- Endpoint test on a dense set (both sides of the horizon). -/
def Clears (x : X) : Prop :=
  ∀ b : ℝ, b ≠ 0 → ∃ n : ℕ, ‖R.endpoint 1 (-n) x b‖ ≤ 1

/-- To bound the profile everywhere, it suffices to clear the single TT channel
along a dense set of angles. -/
theorem bound (hc : Dense {x | R.Clears x}) :
    ∃ C, ∀ x b, ‖R.w x b‖ ≤ C := by
  have blocks (i) : R.BlockBound i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i = 1
      · subst i
        obtain ⟨C, hC⟩ := R.endpoint_bound ih
        refine ⟨max (C + 1) 0, fun x b => ?_⟩
        by_cases hb : b = 0
        · rw [hb, R.zero, mulVec_zero, norm_zero]
          exact le_max_right ..
        refine le_trans ?_ (le_max_left ..)
        have cw : Continuous (fun y => R.w y b) := continuous_iff_continuousAt.mpr fun y =>
          (R.cw y b hb).comp (f := fun y => (y, b))
            (continuousAt_id.prodMk continuousAt_const)
        refine closure_minimal ?_
          (isClosed_le ((F.cp 1).matrix_mulVec cw).norm continuous_const) (hc x)
        intro y hy
        obtain ⟨n, hn⟩ := hy b hb
        exact (norm_le_norm_sub_add _ _).trans (add_le_add (hC y b n) hn)
      · exact R.fast hi ih
  choose C hC using blocks
  refine ⟨∑ i, C i, fun x b => ?_⟩
  rw [← (F.split x).decomp (R.w x b)]
  exact norm_sum_le_of_le _ fun i _ => hC i x b

end Recurrence

/-!
## Model zoom limit

Hg3. Rescale the profile of the indicial recurrence and follow it into the past,
towards the source. The resulting profiles shadow a power-bounded constant-coefficient
system with summably small errors. This gives a continuous zoom limit, vanishing as
the rescaled normal variable goes to infinity, without differentiating any polarizations.
For convenience use the *reciprocal* rescaled normal variable as parameter.
-/

/-! ### Perturbative lemma -/

section

variable {E : Type} [NormedAddCommGroup E]

/-- Power-bounded system with a summable error budget. -/
structure Shadow (E : Type) [NormedAddCommGroup E] where
  T : ℕ → E → E
  K : ℝ
  δ : ℕ → ℝ
  zero (x) : T 0 x = x
  sub (n x y) : T n (x - y) = T n x - T n y
  mul (n x) : T n (T 1 x) = T (n+1) x
  bound (n x) : ‖T n x‖ ≤ K * ‖x‖
  nonneg : 0 ≤ K
  error (n) : 0 ≤ δ n
  summable : Summable δ

namespace Shadow

variable (S : Shadow E)

def Follows (u : ℕ → E) : Prop :=
  ∀ n, ‖u (n+1) - S.T 1 (u n)‖ ≤ S.δ n * (1 + ‖u n‖)

variable {S}

lemma Follows.step {u} (h : S.Follows u) (n j) :
    dist (S.T j (u (n+1))) (S.T (j+1) (u n)) ≤ S.K * S.δ n * (1 + ‖u n‖) := by
  rw [dist_eq_norm, ← S.mul, ← S.sub, mul_assoc]
  exact (S.bound ..).trans (mul_le_mul_of_nonneg_left (h n) S.nonneg)

variable (S)

lemma uniform {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, S.Follows u → ‖u 0‖ ≤ L → ∀ n, 1 + ‖u n‖ ≤ C := by
  let A := 1 + S.K * L
  let g n := S.K * S.δ n
  have hA : 0 ≤ A := add_nonneg zero_le_one (mul_nonneg S.nonneg hL)
  have hg n : 0 ≤ g n := mul_nonneg S.nonneg (S.error _)
  refine ⟨Real.exp (∑' n, g n) * A, mul_nonneg (Real.exp_pos _).le hA,
    fun u hu hinit n => ?_⟩
  let z n := Real.exp (∑ m ∈ Finset.range n, g m) * A
  have claim (n j) : 1 + ‖S.T j (u n)‖ ≤ z n := by
    induction n generalizing j with
    | zero =>
      unfold z A
      rw [Finset.range_zero, Finset.sum_empty, Real.exp_zero, one_mul]
      exact add_le_add le_rfl ((S.bound ..).trans (mul_le_mul_of_nonneg_left hinit S.nonneg))
    | succ n ih =>
      have hn := ih 0
      rw [S.zero] at hn
      calc
        _ ≤ 1 + (dist (S.T j (u (n+1))) (S.T (j+1) (u n)) + ‖S.T (j+1) (u n)‖) :=
          by rw [dist_eq_norm]; exact add_le_add le_rfl (norm_le_norm_sub_add ..)
        _ ≤ (g n + 1) * z n := by
          rw [add_left_comm, add_mul, one_mul]
          exact add_le_add ((hu.step ..).trans (mul_le_mul_of_nonneg_left hn (hg n))) (ih _)
        _ ≤ Real.exp (g n) * z n :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (mul_nonneg (Real.exp_pos _).le hA)
        _ = z (n+1) := by
          unfold z
          rw [Finset.sum_range_succ, add_comm _ (g n), Real.exp_add, mul_assoc]
  rw [← S.zero (u n)]
  exact (claim n 0).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((S.summable.mul_left S.K).sum_le_tsum _ fun _ _ => hg _)) hA)

lemma compare {L ε : ℝ} (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ k, ∀ u v, S.Follows u → S.Follows v → ‖u 0‖ ≤ L → ‖v 0‖ ≤ L →
      ∀ n ≥ k, dist (u n) (v n) ≤ ε + S.K * dist (u k) (v k) := by
  obtain ⟨C, _, hc⟩ := S.uniform hL
  let g m := S.K * S.δ m * C
  let f (n : ℕ) := ∑ m ∈ Finset.range n, (g m + g m)
  have gs : Summable g := (S.summable.mul_left S.K).mul_right C
  have seq : CauchySeq f := (gs.add gs).hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp seq ε he
  refine ⟨k, fun u v hu hv hu0 hv0 n hn => ?_⟩
  have claim (j) : dist (S.T j (u n)) (S.T j (v n)) ≤
      f n - f k + S.K * dist (u k) (v k) := by
    induction n, hn using Nat.le_induction generalizing j with
    | base =>
      rw [sub_self, zero_add, dist_eq_norm, dist_eq_norm, ← S.sub]
      exact S.bound ..
    | succ n hn ih =>
      have hstep (w) (hw : S.Follows w) (hw0 : ‖w 0‖ ≤ L) :
          dist (S.T j (w (n+1))) (S.T (j+1) (w n)) ≤ g n :=
        (hw.step ..).trans (mul_le_mul_of_nonneg_left (hc _ hw hw0 _)
          (mul_nonneg S.nonneg (S.error _)))
      have step : f (n+1) = f n + (g n + g n) := Finset.sum_range_succ _ _
      rw [step, add_comm (f n), add_sub_assoc, add_assoc]
      refine (dist_triangle _ (S.T (j+1) (u n)) _).trans ?_
      rw [add_assoc (g n)]
      refine add_le_add (hstep u hu hu0) ?_
      rw [dist_comm]
      refine (dist_triangle _ (S.T (j+1) (v n)) _).trans (add_le_add (hstep v hv hv0) ?_)
      rw [dist_comm]
      exact ih _
  rw [← S.zero (u n), ← S.zero (v n)]
  exact (claim _).trans (add_le_add
    ((le_abs_self _).trans (hk n hn k le_rfl).le) le_rfl)

variable {S}

lemma Follows.ultralimit [ProperSpace E] {u} (h : S.Follows u) (l : Ultrafilter ℕ) :
    Tendsto u ↑l (𝓝 (limUnder l u)) := by
  obtain ⟨C, _, hc⟩ := S.uniform (norm_nonneg (u 0))
  have hmem (n) : u n ∈ Metric.closedBall 0 C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_left zero_le_one).trans (hc _ h le_rfl _)
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : E) C).ultrafilter_le_nhds
    (l.map u) (le_principal_iff.mpr (show ∀ᶠ n in (l : Filter ℕ), _ from
      Eventually.of_forall hmem))
  exact tendsto_nhds_limUnder ⟨x, hx⟩

theorem joint_limit [ProperSpace E] {Z : Type} [TopologicalSpace Z]
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    {u : ℕ → Z → E} {x : Z} (hu : ∀ n, ContinuousAt (u n) x)
    (hf : ∀ᶠ y in 𝓝 x, S.Follows (fun n => u n y)) :
    Tendsto (fun z : ℕ × Z => u z.1 z.2) ((l : Filter ℕ) ×ˢ 𝓝 x)
      (𝓝 (limUnder l (fun n => u n x))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he3 : 0 < ε/3 := by positivity
  obtain ⟨k, hk⟩ := S.compare (add_nonneg (norm_nonneg (u 0 x)) zero_le_one) he3
  have ev : ∀ᶠ y in 𝓝 x, S.K * dist (u k y) (u k x) < ε/3 := by
    exact (((hu k).dist tendsto_const_nhds).const_mul S.K).eventually_lt_const
      (by rw [dist_self, mul_zero]; exact he3)
  filter_upwards [tendsto_snd.eventually hf,
    tendsto_snd.eventually ev,
    tendsto_snd.eventually ((hu 0).norm.eventually_lt_const (lt_add_one _)),
    tendsto_fst.eventually ((eventually_ge_atTop k).filter_mono hl),
    tendsto_fst.eventually (Metric.tendsto_nhds.mp
      (hf.self_of_nhds.ultralimit l) _ he3)] with ⟨n,y⟩ hy hdist hy0 hn hz
  change dist (u n y) _ < _
  rw [show ε = (ε/3 + ε/3) + ε/3 by ring]
  exact (dist_triangle _ (u n x) _).trans_lt (add_lt_add
    ((hk _ _ hy hf.self_of_nhds hy0.le (le_add_of_nonneg_right zero_le_one) n hn).trans_lt
      (add_lt_add_right hdist _)) hz)

end Shadow
end

/-! ### Source asymptotics -/

variable {F}

namespace FlagCocycle

/-- Scaled matrix for a step into the past. -/
def past (F : FlagCocycle I X) (s : ℝ) (x : X) :=
  s • F.a (-1) x

/-- Scaled diagonal return in TT, ending at x. -/
def tt (F : FlagCocycle I X) (s : ℝ) (x : X) :=
  s⁻¹ • F.d 1 1 (F.f (-1) x)

/-- Structure is only required around points where we test the endpoint. -/
structure Sharp (F : FlagCocycle I X) (s : ℝ) (q x : X) : Prop where
  pos : 0 < s
  small : s < 1
  past : ∃ C, ∀ n : ℕ, ‖(F.past s q)^n‖ ≤ C
  tt : ∃ C, ∀ n : ℕ, ‖(F.tt s q)^n‖ ≤ C
  tends : Tendsto (fun n : ℕ => F.f (-n) x) atTop (𝓝 q)
  errors : ∃ g : ℕ → ℝ, Summable g ∧ ∀ᶠ y in 𝓝 x, ∀ n : ℕ,
    ‖F.past s (F.f (-n) y) - F.past s q‖ ≤ g n ∧
    ‖F.tt s (F.f (-n) y) - F.tt s q‖ ≤ g n

def ret (F : FlagCocycle I X) (s : ℝ) (x : X) (n : ℕ) :=
  (s⁻¹)^n • F.d 1 n (F.f (-n) x)

variable {s : ℝ} {q x : X}

lemma Sharp.ret_bound (h : F.Sharp s q x) :
    ∃ C, ∀ n, ‖F.ret s x n‖ ≤ C := by
  let A := F.tt s q
  obtain ⟨C, hc⟩ := h.tt
  obtain ⟨g, gs, hg⟩ := h.errors
  have g0 n := (norm_nonneg _).trans (hg.self_of_nhds n).2
  have est (M N : Matrix I I ℂ) : ‖M * N‖ ≤ matFactor I * ‖N‖ * ‖M‖ := by
    rw [mul_right_comm]
    exact mat_mul_le ..
  let S : Shadow (Matrix I I ℂ) := {
    T := fun n M => M * A^n
    K := matFactor I * C
    δ := fun n => matFactor I * g n
    zero := fun M => by rw [pow_zero, mul_one]
    sub := fun _ _ _ => sub_mul ..
    mul := fun n M => by rw [pow_one, pow_succ', mul_assoc]
    bound := fun n M => (est ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc n) (matFactor_nonneg _)) (norm_nonneg M))
    nonneg := mul_nonneg (matFactor_nonneg _) ((norm_nonneg _).trans (hc 0))
    error := fun n => mul_nonneg (matFactor_nonneg _) (g0 n)
    summable := gs.mul_left _
  }
  let M := F.ret s x
  have follows : S.Follows M := by
    intro n
    have step : M (n+1) = M n * F.tt s (F.f (-n) x) := by
      unfold M ret FlagCocycle.tt
      rw [Nat.cast_add, Nat.cast_one, neg_add_rev, F.f_add, F.d_add, F.cancel',
        smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]
    change ‖M (n+1) - M n * A^1‖ ≤ matFactor I * g n * _
    rw [step, pow_one, ← mul_sub]
    exact (est ..).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hg.self_of_nhds n).2 (matFactor_nonneg _))
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) (S.error n))
  obtain ⟨D, _, hd⟩ := S.uniform (norm_nonneg (M 0))
  exact ⟨D, fun n => (le_add_of_nonneg_left zero_le_one).trans (hd M follows le_rfl n)⟩

end FlagCocycle

namespace Recurrence

variable (R : Recurrence F)

def rescale (s : ℝ) (n : ℕ) (z : X × ℝ) :=
  s^n • R.w (F.f (-n) z.1) (R.r (-n) z.1 * z.2⁻¹)

lemma rescale_zero (s : ℝ) (n : ℕ) (x) : R.rescale s n (x,0) = 0 := by
  simp only [rescale, _root_.inv_zero, mul_zero, R.zero, smul_zero]

def profile (l : Ultrafilter ℕ) (s : ℝ) (z : X × ℝ) :=
  limUnder l (fun n => R.rescale s n z)

lemma continuous_rescale (s : ℝ) (n : ℕ) : Continuous (R.rescale s n) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have cr := ((R.cr (-n)).comp continuous_fst).continuousAt (x := z)
  by_cases hz : z.2 = 0
  · refine (continuousAt_const (y := 0)).congr_of_eventuallyEq ?_
    obtain ⟨C, hC⟩ := R.far
    have ev : ∀ᶠ p in 𝓝 z, C * |p.2| < R.r (-n) p.1 :=
      (continuousAt_const.mul continuousAt_snd.abs).eventually_lt cr
        (by rw [Pi.mul_apply, hz, abs_zero, mul_zero]; exact R.r_pos ..)
    filter_upwards [ev] with ⟨y,t⟩ hy
    by_cases ht : t = 0
    · subst t; exact R.rescale_zero ..
    rw [rescale, hC, smul_zero]
    rw [abs_mul, abs_inv, abs_of_pos (R.r_pos ..), ← div_eq_mul_inv]
    exact (le_div_iff₀ (abs_pos.mpr ht)).mpr hy.le
  let g := fun p : X × ℝ => (F.f (-n) p.1, R.r (-n) p.1 * p.2⁻¹)
  have cg : ContinuousAt g z := ((F.cf _).comp continuous_fst).continuousAt.prodMk
    (cr.mul (continuousAt_snd.inv₀ hz))
  have hb : (g z).2 ≠ 0 := mul_ne_zero (R.r_pos ..).ne' (inv_ne_zero hz)
  exact (continuousAt_const (y := s^n)).smul ((R.cw _ _ hb).comp (f := g) cg)

variable {s : ℝ} {q x : X}

variable [CompactSpace X]

private lemma rescale_step (hs : 0 < s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n z, ‖R.rescale s (n+1) z -
      F.past s (F.f (-n) z.1) *ᵥ R.rescale s n z‖ ≤ D * s^n := by
  obtain ⟨C, hc⟩ := R.back
  refine ⟨s * max C 0, mul_nonneg hs.le (le_max_right ..), fun n z => ?_⟩
  rw [rescale, rescale, Nat.cast_add, Nat.cast_one, neg_add_rev, F.f_add, R.r_add,
    mul_assoc, FlagCocycle.past, smul_mulVec, mulVec_smul,
    smul_smul, pow_succ', ← smul_sub, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hs.le (pow_nonneg hs.le _)),
    mul_right_comm s (s^n)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hc ..).trans (le_max_left ..)) hs.le) (pow_nonneg hs.le _)

variable {l : Ultrafilter ℕ}

theorem tendsto_profile (hl : (l : Filter ℕ) ≤ atTop)
    (h : F.Sharp s q x) (t : ℝ) :
    Tendsto (fun z : ℕ × X × ℝ => R.rescale s z.1 z.2)
      ((l : Filter ℕ) ×ˢ 𝓝 (x,t)) (𝓝 (R.profile l s (x,t))) := by
  obtain ⟨C, hc⟩ := h.past
  obtain ⟨D, hD, hd⟩ := R.rescale_step h.pos
  obtain ⟨g, gs, hg⟩ := h.errors
  have gp n := (norm_nonneg _).trans (hg.self_of_nhds n).1
  let A := F.past s q
  let S : Shadow (I → ℂ) := {
    T := fun n v => A^n *ᵥ v
    K := matFactor I * C
    δ := fun n => D * s^n + matFactor I * g n
    zero := fun v => by rw [pow_zero, one_mulVec]
    sub := fun _ _ _ => mulVec_sub ..
    mul := fun n v => by rw [mulVec_mulVec, pow_one, pow_succ]
    bound := fun n v => (vec_le ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc _) (matFactor_nonneg _)) (norm_nonneg _))
    nonneg := mul_nonneg (matFactor_nonneg _) ((norm_nonneg _).trans (hc 0))
    error := fun n => add_nonneg (mul_nonneg hD (pow_nonneg h.pos.le _))
      (mul_nonneg (matFactor_nonneg _) (gp n))
    summable := ((summable_geometric_of_lt_one h.pos.le h.small).mul_left _).add (gs.mul_left _)
  }
  refine Shadow.joint_limit (S := S) hl (fun n => (R.continuous_rescale ..).continuousAt) ?_
  filter_upwards [continuousAt_fst.eventually hg] with z hz
  intro n
  let v := R.rescale s n z
  change ‖_ - A^1 *ᵥ v‖ ≤ S.δ n * (1 + ‖v‖)
  rw [pow_one, mul_add, mul_one]
  have d1 : D * s^n ≤ S.δ n :=
    le_add_of_nonneg_right (mul_nonneg (matFactor_nonneg _) (gp n))
  have d2 : matFactor I * g n ≤ S.δ n :=
    le_add_of_nonneg_left (mul_nonneg hD (pow_nonneg h.pos.le _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ((hd n z).trans d1) ?_)
  rw [← sub_mulVec]
  exact (vec_le ..).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hz n).1 (matFactor_nonneg _)).trans d2) (norm_nonneg _))

lemma profile_tendsto (hl : (l : Filter ℕ) ≤ atTop)
    (h : F.Sharp s q x) (t : ℝ) :
    Tendsto (fun n => R.rescale s n (x,t)) l (𝓝 (R.profile l s (x,t))) :=
  (R.tendsto_profile hl h t).comp (tendsto_id.prodMk tendsto_const_nhds)

lemma continuousAt_profile (hl : (l : Filter ℕ) ≤ atTop)
    (h : F.Sharp s q x) (t : ℝ) :
    ContinuousAt (R.profile l s) (x,t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨A, hA, B, hB, hu⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (R.tendsto_profile hl h t) _ (half_pos he))
  filter_upwards [hB] with z hz
  let u n := R.rescale s n z
  let K := Metric.closedBall (R.profile l s (x,t)) (ε/2)
  have mem : ∀ᶠ n in (l : Filter ℕ), u n ∈ K := hA.mono fun _ hn => (hu hn hz).le
  obtain ⟨v, hv, ht⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds
    (l.map u) (le_principal_iff.mpr (show K ∈ (l.map u : Filter _) from mem))
  have tends : Tendsto u ↑l (𝓝 v) := ht
  have eq : R.profile l s z = v := tends.limUnder_eq
  rw [eq]
  exact (Metric.mem_closedBall.mp hv).trans_lt (half_lt_self he)

omit [CompactSpace X] in
lemma profile_zero (l : Ultrafilter ℕ) (s x) : R.profile l s (x,0) = 0 := by
  unfold profile
  simp_rw [R.rescale_zero]
  exact tendsto_const_nhds.limUnder_eq

lemma tendsto_projection (hl : (l : Filter ℕ) ≤ atTop)
    (h : F.Sharp s q x) (i : Fin 3) (t : ℝ) :
    Tendsto (fun n : ℕ => F.p (F.f (-n) x) i *ᵥ R.rescale s n (x,t)) l
      (𝓝 (F.p q i *ᵥ R.profile l s (x,t))) :=
  ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp
    ((((F.cp i).tendsto _).comp (h.tends.mono_left hl)).prodMk_nhds
      (R.profile_tendsto hl h t))

lemma gauge_profile (hl : (l : Filter ℕ) ≤ atTop)
    (h : F.Sharp s q x) (t : ℝ) :
    F.p q 0 *ᵥ R.profile l s (x,t) = 0 := by
  obtain ⟨C, hC⟩ := R.gauge_bound
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.pos.le h.small).mul_const C
  rw [zero_mul] at ht
  refine tendsto_nhds_unique (R.tendsto_projection hl h _ _) ?_
  refine squeeze_zero_norm ?_ (ht.mono_left hl)
  intro n
  rw [rescale, mulVec_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg h.pos.le _)]
  exact mul_le_mul_of_nonneg_left (hC ..) (pow_nonneg h.pos.le _)

theorem clears (hl : (l : Filter ℕ) ≤ atTop) (h : F.Sharp s q x)
    (htt : ∀ t : ℝ, F.p q 1 *ᵥ R.profile l s (x,t) = 0) :
    R.Clears x := by
  intro b _
  obtain ⟨C, hc⟩ := h.ret_bound
  let v (n : ℕ) := F.p (F.f (-n) x) 1 *ᵥ R.rescale s n (x,b⁻¹)
  have hv : Tendsto v l (𝓝 0) := htt b⁻¹ ▸ R.tendsto_projection hl h 1 b⁻¹
  have ht := hv.norm.const_mul (matFactor I * C)
  rw [norm_zero, mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const one_pos).exists
  refine ⟨n, ?_⟩
  have eq : F.ret s x n *ᵥ v n = R.endpoint 1 (-n) x b := by
    unfold FlagCocycle.ret v
    rw [smul_mulVec, mulVec_mulVec, F.d_proj, rescale, inv_inv, mulVec_smul,
      inv_pow, inv_smul_smul₀ (pow_ne_zero _ h.pos.ne'), endpoint, neg_neg]
  rw [← eq]
  exact (vec_le ..).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hc n) (matFactor_nonneg _)) (norm_nonneg _)).trans hn.le)

end Recurrence

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet
