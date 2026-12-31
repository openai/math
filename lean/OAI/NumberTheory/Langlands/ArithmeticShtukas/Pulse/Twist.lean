module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Fold
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
public import OAI.NumberTheory.Langlands.Witt.Frame.FrameUnit
import OAI.NumberTheory.Langlands.Fr.Clear

/-!
# Integral comparisons for twisted frames
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr Sheet

variable {p : ℕ} [Fact p.Prime]
local notation "R" => FrameC p
local notation "A" => AinfC p
local notation "P" => logP p

/-- Through depth `d`, first scalar lattice lies in second. -/
def Fits (d : ℝ) (x y : Rˣ) : Prop := IsInt d ((x / y).val)

variable {d : ℝ} {x y z w : (FrameC p)ˣ}

namespace Fits

lemma mono (h : Fits d x y) {e : ℝ} (he : e ≤ d) : Fits e x y := IsInt.mono h he

@[refl] lemma refl (x : Rˣ) : Fits d x x := by
  rw [Fits, div_self']
  exact isInt_one

lemma trans (h : Fits d x y) (k : Fits d y z) : Fits d x z := by
  rw [Fits, ← div_mul_div_cancel x y, Units.val_mul]
  exact IsInt.mul h k

lemma mul (h : Fits d x y) (k : Fits d z w) : Fits d (x * z) (y * w) := by
  rw [Fits, ← div_mul_div_comm, Units.val_mul]
  exact IsInt.mul h k

lemma pow (h : Fits d x y) (n : ℕ) : Fits d (x ^ n) (y ^ n) := by
  rw [Fits, ← div_pow, Units.val_pow_eq_pow_val]
  exact IsInt.pow h n

lemma one (h : IsInt d x.val) : Fits d x 1 := by rwa [Fits, div_one]

lemma pow_mono (h : Fits d x 1) {m n : ℕ} (le : m ≤ n) : Fits d (x ^ n) (x ^ m) := by
  rw [← Nat.sub_add_cancel le, pow_add]
  simpa only [one_pow, one_mul] using (h.pow (n - m)).mul (refl (x ^ m))

lemma prod {ι : Type*} {x y : ι → Rˣ} {s : Finset ι} (h : ∀ i ∈ s, Fits d (x i) (y i)) :
    Fits d (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using refl (d := d) (1 : Rˣ)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih (fun i hi => h _ (Finset.mem_insert_of_mem hi)))

lemma ofApprox (a : A) (h : x.val - algebraMap A R a * y.val ∈ ideal p d) :
    Fits d x y := by
  use a
  simpa only [div_eq_mul_inv, Units.val_mul, sub_mul, mul_assoc, y.mul_inv, mul_one] using
    Ideal.mul_mem_right ((y⁻¹).val) (ideal p d) h

lemma ofEq (h : x.val - y.val ∈ ideal p d) : Fits d x y :=
  ofApprox 1 (by rwa [map_one, one_mul])

end Fits

/-- The residual fiber. -/
def ruby (p : ℕ) [Fact p.Prime] : (FrameC p)ˣ := Witt.Frame.p_isUnit.unit

lemma fits_ruby : Fits d (ruby p) 1 := .one (isInt_natCast _)

lemma fits_beta (n : ℤ) : Fits d (betaU p n) 1 := .one (isInt_algebraMap _)

lemma fits_bite (n : ℤ) (h : d ≤ bite p n) :
    Fits d (betaU p n) (ruby p) ∧ Fits d (ruby p) (betaU p n) := by
  have g : (betaU p n).val - (ruby p).val ∈ ideal p d := ideal_anti h (beta_contact p n)
  exact ⟨.ofEq g, .ofEq (by rw [← neg_sub]; exact neg_mem g)⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Fr p ι} {g : GL ι ℚ_[p]}

lemma subAt_diag {a b : ι → Rˣ} (h : ∀ i, Fits d (a i) (b i)) :
    SubAt d (gdiag a) (gdiag b) := by
  intro i j
  rw [← map_inv, ← map_mul, mul_comm b⁻¹, ← div_eq_mul_inv, val_gdiag]
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    exact h i
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact isInt_zero

lemma FrSplit.subAt {a b : ι → Rˣ} (s : FrSplit U g)
    (h : ∀ i, Fits d (a i) (b i)) :
    SubAt d (twist U g a) (twist U g b) := by
  obtain ⟨c,k⟩ := s
  apply ((k d).1.left _).trans
  refine SubAt.trans ?_ ((k d).2.left _)
  rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  exact (subAt_diag fun i => (h i).mul (.refl _)).left _

lemma twist_one (U : Fr p ι) (g : GL ι ℚ_[p]) : twist U g 1 = rat g := by
  rw [twist, map_one, mul_one, inv_mul_cancel_left]

lemma split_one : FrSplit (1 : Fr p ι) 1 := by
  use 1
  rw [map_one, map_one, mul_one]
  exact fun _ => ⟨.refl _,.refl _⟩

lemma diag_ruby : gdiag (fun _ => ruby p) = rat (uniform p ι) := by
  apply Units.ext
  rw [val_gdiag, rat_uniform_val]
  change Matrix.scalar ι (p : R) = (p : Matrix ι ι R)
  rw [map_natCast]

lemma twist_ruby_mul (U : Fr p ι) (g : GL ι ℚ_[p]) (a : ι → Rˣ) :
    twist U g ((fun _ => ruby p) * a) = rat (uniform p ι) * twist U g a := by

  rw [twist, twist, map_mul, diag_ruby, ← mul_assoc U⁻¹,
    ← (rat_uniform_commute _).eq]
  simp only [mul_assoc]

lemma twist_ruby_pow (U : Fr p ι) (g : GL ι ℚ_[p]) (m : ℕ) :
    twist U g (fun _ => ruby p ^ m) = rat (uniform p ι ^ m * g) := by
  change twist U g ((fun _ => ruby p)^m) = _
  rw [twist, map_pow, diag_ruby, ← ((rat_uniform_commute _).pow_left _).eq, mul_assoc,
    inv_mul_cancel_left, map_mul, map_pow]

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : Sheet ι κ)
  (θ : Equiv.Perm ι)

lemma Sheet.step_path (U : Fr p ι) (g : GL ι ℚ_[p]) :
    StepOn (S.path p θ U g) (slit p) :=
  ((S.step_fold θ _ (logP_pos p) _ _).map (twist U g)).mono Set.Ioc_subset_Icc_self

omit [Fintype ι] [DecidableEq ι] in
lemma Sheet.fits (u : ℝ) (i : ι) :
    Fits d (S.fold P θ (betaU p) u i) 1 := by
  rw [S.fold_eq θ _ (logP_pos p) (Finset.Subset.refl _)]
  simpa only [one_pow, Finset.prod_const_one] using
    Fits.prod (s := S.roll P u) (fun n _ => (fits_beta (d := d) (p := p) n).pow (S.turn P θ n u i))

omit [Fintype ι] [DecidableEq ι] in
lemma Sheet.fits_mono (u : ℝ) (i : ι) {Z : Sheet ι κ'} (le : Z.count ≤ S.count) :
    Fits d (S.fold P θ (betaU p) u i) (Z.fold P θ (betaU p) u i) := by
  rw [S.fold_eq θ _ (logP_pos p) (Finset.subset_union_left (s₂ := Z.roll P u)),
    Z.fold_eq θ _ (logP_pos p) (Finset.subset_union_right (s₁ := S.roll P u))]
  exact Fits.prod fun _ _ => (fits_beta _).pow_mono (le _ _)

lemma Sheet.upper (s : FrSplit U g) (u : ℝ) :
    SubAt d (S.path p θ U g u) (rat g) := by
  rw [← twist_one U g]
  exact s.subAt (S.fits θ u)

lemma Sheet.ordered (s : FrSplit U g) (u : ℝ) {Z : Sheet ι κ'} (le : Z.count ≤ S.count) :
    SubAt d (S.path p θ U g u) (Z.path p θ U g u) :=
  s.subAt (fun i => S.fits_mono θ u i le)

lemma contact_time (p : ℕ) [Fact p.Prime] (n : ℤ) (u : ℝ) :
    logP p * Real.exp (u + n * logP p) * Real.exp (-u) = bite p n := by
  rw [mul_assoc, ← Real.exp_add, add_comm u, add_assoc, add_neg_cancel, add_zero,
    ← Real.log_zpow, Real.exp_log (zpow_pos (by
      exact_mod_cast (Fact.out : p.Prime).pos) _), bite]

omit [Fintype ι] [DecidableEq ι] in
lemma Sheet.bite_le (u : ℝ) (n : ℤ) {t : ℝ}
    (h : ∀ a, t ≤ P * Real.exp (S.lo a))
    (hn : n ∈ S.roll P u) :
    t * Real.exp (-u) ≤ Pulse.bite p n := by
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hn
  rw [← contact_time p n u]
  refine mul_le_mul_of_nonneg_right ((h a).trans (mul_le_mul_of_nonneg_left ?_ (logP_pos p).le))
    (Real.exp_pos _).le
  exact Real.exp_le_exp.mpr (((mem_turns (logP_pos p)).mp ha).1.le)

omit [Fintype ι] [DecidableEq ι] in
lemma Sheet.fits_base (u : ℝ) (i : ι) {t : ℝ}
    (h : ∀ a, t ≤ P * Real.exp (S.lo a)) :
    Fits (t * Real.exp (-u)) (S.fold P θ (betaU p) u i) (ruby p ^ S.times P θ u i) ∧
    Fits (t * Real.exp (-u)) (ruby p ^ S.times P θ u i) (S.fold P θ (betaU p) u i) := by
  rw [S.fold_eq θ _ (logP_pos p) (Finset.Subset.refl _),
    S.times_eq θ (logP_pos p) (Finset.Subset.refl _), ← Finset.prod_pow_eq_pow_sum]
  exact ⟨Fits.prod (fun n hn => (fits_bite n (S.bite_le u n h hn)).1.pow _),
    Fits.prod (fun n hn => (fits_bite n (S.bite_le u n h hn)).2.pow _)⟩

omit [Fintype ι] [DecidableEq ι] in
lemma single_fits_base (j : ι) {a z : ℝ} {m : ℕ} (le : z - a ≤ m * P)
    (u : ℝ) (i : ι) :
    Fits (P * Real.exp a * Real.exp (-u)) (ruby p ^ m)
      ((single j a z).fold P θ (betaU p) u i) :=
  (fits_ruby.pow_mono (times_single_le θ (logP_pos p) j a z u i le)).trans
    ((single j a z).fits_base θ u i (fun _ => le_rfl)).2

lemma short_bounds (s : FrSplit U g) (j : ι) {a z : ℝ} {m : ℕ} (le : z - a ≤ m * P) :
    Bounds g (uniform p ι ^ m * g) ((single j a z).path p θ U g) (P * Real.exp a) where
  step := Sheet.step_path ..
  le := lat_uniform_pow ..
  lower u _ := by
    rw [← twist_ruby_pow U g]
    exact s.subAt (single_fits_base θ j le u)
  upper u _ := Sheet.upper _ _ s u

lemma last_turn (s : FrSplit U g) (j : ι) {a z : ℝ} (h : a ≤ z) (u : ℝ) :
    SubAt (P * Real.exp z * Real.exp (-u))
      (rat (uniform p ι) * (single j a z).path p θ U g u)
      ((single j a (z + P)).path p θ U g u) := by
  rw [Sheet.path, Sheet.path, ← twist_ruby_mul, fold_split_single _ _ (logP_pos p) j h
    (le_add_of_nonneg_right (logP_pos p).le), mul_comm _ ((single j z _).fold P θ (betaU p) u)]
  apply s.subAt
  intro i
  simp only [Pi.mul_apply]
  have k := single_fits_base θ j (by simp : z + P - z ≤ ((1 : ℕ) : ℝ) * P) u i
  rw [pow_one] at k
  exact k.mul (.refl _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Contact of a single turn

At a slit frequency with a unique turn, if another sheet occupies the
previous matching turn then it imposes the single condition through
the previous bite. A scalar uniformizer power k instead imposes the single
condition through k times its own bite.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period Digit Fr Sheet

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "P" => logP p

private lemma pow_mem {x : R} {d : ℝ} (h : x ∈ ideal p d) (k : ℕ) :
    x^(k+1) ∈ ideal p ((k+1) * d) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul, Nat.cast_succ, ideal, add_div]
    exact Witt.Frame.mul_mem_ideal ih h

lemma ruby_fits_pow (n : ℤ) (k : ℕ) (hk : 0 < k) :
    Fits (k * bite p n) (ruby p ^ k) (betaU p n) := by
  obtain _|k := k
  · exact absurd hk (lt_irrefl _)
  have dvd := sub_dvd_pow_sub_pow (p : A) (p - beta p n) (k+1)
  rw [sub_sub_cancel] at dvd
  obtain ⟨a,e⟩ := dvd
  apply Fits.ofApprox a
  rw [Units.val_pow_eq_pow_val, Nat.cast_succ, mul_comm (algebraMap _ _ a)]
  change (p : R)^(k+1) - algebraMap A R (beta p n) * _ ∈ _
  rw [← map_mul, ← e, map_sub, map_pow, map_pow, map_sub, map_natCast, sub_sub_cancel]
  exact pow_mem (by rw [← neg_sub]; exact neg_mem (beta_contact p n)) k

variable {ι κ : Type} [Fintype κ] (S : Sheet ι κ) (θ : Equiv.Perm ι)

lemma Sheet.fits_of_turn {n : ℤ} {u : ℝ} {i : ι}
    (h : 0 < S.turn P θ n u i) (d : ℝ) :
    Fits d (S.fold P θ (betaU p) u i) (betaU p n) := by
  have hn : n ∈ S.roll P u := by
    by_contra e
    exact h.ne' (S.turn_zero θ (logP_pos p) e i)
  rw [S.fold_eq θ _ (logP_pos p) (Finset.Subset.refl _), ← Finset.mul_prod_erase _ _ hn]
  have a : Fits d (betaU p n ^ S.turn P θ n u i) (betaU p n ^ 1) :=
    (fits_beta n).pow_mono h
  have b := Fits.prod (d := d) (s := (S.roll P u).erase n)
    (fun m _ => (fits_beta (p := p) m).pow (S.turn P θ m u i))
  simpa only [pow_one, one_pow, Finset.prod_const_one, mul_one] using a.mul b

lemma turns_of_short {a z u : ℝ} (width : z - a ≤ P)
    {n : ℤ} (hn : n ∈ turns P a z u) :
    turns P a z u = {n} :=
  Finset.eq_singleton_iff_unique_mem.mpr ⟨hn, fun _ hm => Finset.card_le_one.mp
    (turns_card_le_one (logP_pos p) u width) _ hm _ hn⟩

variable [Fintype ι] [DecidableEq ι] {U : Fr p ι} {g : GL ι ℚ_[p]}

lemma tag_bite (s : FrSplit U g) (j : ι) {a z u : ℝ} (width : z - a ≤ P)
    {n : ℤ} (hn : n ∈ turns P a z u) (k : ℕ) (hk : 0 < k) :
    SubAt (k * bite p n) (rat (uniform p ι ^ k * g)) ((single j a z).path p θ U g u) := by
  rw [← twist_ruby_pow U]
  refine s.subAt fun i => ?_
  rw [fold_single _ _ (logP_pos p), turns_of_short width hn, Finset.prod_singleton]
  split
  · exact ruby_fits_pow n k hk
  · simpa only [one_pow] using (fits_ruby (p := p) (d := k * bite p n)).pow k

lemma prev_bite (s : FrSplit U g) (j : ι) {a z u : ℝ} (width : z - a ≤ P)
    {n : ℤ} (hn : n ∈ turns P a z u)
    (h : 0 < S.count (u + n * P - P) (θ j)) :
    SubAt (bite p (n-1)) (S.path p θ U g u) ((single j a z).path p θ U g u) := by
  refine s.subAt fun i => ?_
  rw [fold_single θ (betaU p) (logP_pos p), turns_of_short width hn, Finset.prod_singleton]
  split
  case isFalse => exact S.fits θ u i
  case isTrue e =>
    subst i
    have turnPos : 0 < S.turn P θ (n-1) u (θ^n <| j) := by
      rw [turn, zpow_sub, zpow_one, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply (θ ^ n)⁻¹, inv_mul_cancel, Equiv.Perm.one_apply,
        Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc]
      exact h
    have bite_le : bite p (n-1) ≤ bite p n := by
      have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
      exact mul_le_mul_of_nonneg_left (zpow_right_mono₀ hp (by omega)) (logP_pos p).le
    exact (S.fits_of_turn θ turnPos _).trans
      ((fits_bite (n-1) le_rfl).1.trans (fits_bite n bite_le).2)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
