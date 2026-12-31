module

public import OAI.ArithmeticGeometry.Langlands.FF.Divisors

/-!
# Scalar Frobenius API

Statements on eigenfunctions in the plus annulus ring, including
the fundamental exact sequence (interpolation) at any nonnegative
integral twist. Also a statement on a fractional twist via powers of
Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF

open NumberTheory.Langlands

open Filter Topology

open B

local macro "∀R " p:ident R:ident ", " P:term : term =>
  `(∀ {$p : ℕ} [Fact (Nat.Prime $p)]
    {$R : Type} [NormedCommRing $R] [NormOneClass $R] [NormPowClass $R]
      [IsUltrametricDist $R] [CharP $R $p] [PerfectRing $R $p], $P)

local macro "∀F " p:ident F:ident ", " P:term : term =>
  `(∀ {$p : ℕ} [Fact (Nat.Prime $p)]
    {$F : Type} [NormedField $F] [CompleteSpace $F]
      [IsUltrametricDist $F] [CharP $F $p] [PerfectRing $F $p], $P)

local macro "∀C " p:ident C:ident ", " P:term : term =>
  `(∀ {$p : ℕ} [Fact (Nat.Prime $p)]
    {$C : Type} [NormedField $C] [NormedAlgebra ℚ_[$p] $C]
      [IsUltrametricDist $C] [CompleteSpace $C] [IsAlgClosed $C]
      [NormedAlgebra (Cp $p) $C] [Perfectoid $p $C], $P)

class ScalarTheory [Theory] [Theta] : Prop where
  frob_sub_pow_surjective : ∀R p R, ∀ (n : ℕ), 0 < n → ∀ x : B p R .allPlus,
    ∃ y, frob p R y - p^n * y = x
  fixed_frob : ∀F p F, ∀ x : B p F .allPlus, frob p F x = x →
    ∃ c : ℚ_[p], algebraMap _ _ c = x
  fixed_frob_pow : ∀F p F, ∀ (n : ℕ), 0 < n → ∀ x : B p F .allPlus,
    (frob p F ^ n) x = x →
    x ∈ Submodule.span ℚ_[p] (teich p .allPlus '' {a : F | a ^ (p ^ n) = a})
  exists_degree_one : ∀C p C, ∀ y : C, ∃ x : Bt p C .allPlus,
    frob p _ x = p * x ∧ theta p C (res p _ (Region.le_allPlus _) x) = y
  exists_fraction : ∀C p C, ∀ n : ℕ, 0 < n → ∃ x : Bt p C .allPlus,
    x ≠ 0 ∧ (frob p _ ^ n) x = p * x ∧
    theta p C (res p _ (Region.le_allPlus _) x) = 0
  interpolate : ∀C p C, ∀ (n : ℕ) (y : Bt p C .unit), ∃ x : Bt p C .allPlus,
    frob p _ x = p^n * x ∧
    t p C .unit ^ n ∣ y - res p _ (Region.le_allPlus _) x
  interpolate_ker : ∀C p C, ∀ (n : ℕ) (x : Bt p C .allPlus),
    frob p _ x = p^n * x → t p C .unit ^ n ∣ res p _ (Region.le_allPlus _) x →
    ∃ c : ℚ_[p], x = c • t p C .allPlus ^ n

export ScalarTheory (frob_sub_pow_surjective fixed_frob fixed_frob_pow exists_degree_one
  exists_fraction interpolate interpolate_ker)

namespace B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]

lemma frob_zpow_apply (n : ℤ) (x : B p R .allPlus) :
    (frob p R ^ n) x = phi p R n (fits_allPlus_zpow ..) x := by
  induction n using Int.induction_on with
  | zero => rw [phi_zero, zpow_zero]; rfl
  | succ m ih =>
    rw [add_comm, zpow_add, zpow_one, AlgEquiv.mul_apply, ih, frob_apply, phi_phi]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, ih]
    exact phi_phi x

lemma res_frob_zpow (I : Region) (n : ℤ) (x : B p R .allPlus) :
    res p R I.le_allPlus ((frob p R ^ n) x) = phi p R n (fits_allPlus_zpow ..) x := by
  rw [frob_zpow_apply, res_phi]

lemma gauss_frob_zpow {s : ℝ} (hs : 0 < s) (n : ℤ) (x : B p R .allPlus) :
    gauss s ((frob p R ^ n) x) = gauss (s * (p : ℝ)^n) x := by
  rw [frob_zpow_apply, gauss_phi (Region.mem_allPlus.mpr hs)]

lemma gauss_frob_pow_le {s : ℝ} (hs : 0 < s) (n : ℕ) (x : B p R .allPlus) :
    gauss s ((frob p R ^ n) x) ≤ gauss s x := by
  rw [← zpow_natCast, gauss_frob_zpow hs, zpow_natCast]
  exact gauss_antitone x trivial hs (mul_pos hs (pow_pos (p_pos p) _))
    (le_mul_of_one_le_right hs.le (one_le_pow₀ (one_lt_p p).le))

lemma gauss_pow_p_mul {I : Region} (s : ℝ) (n : ℕ) (x : B p R I) :
    gauss s ((p : B p R I) ^ n * x) = (p : ℝ)⁻¹ ^ n * gauss s x := by
  rw [← map_natCast (algebraMap ℚ_[p] (B p R I)), ← map_pow, ← Algebra.smul_def, gauss_smul,
    norm_pow, Padic.norm_p]

end B

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [NormOneClass A] [NormPowClass A] [CompleteSpace A]
variable [NormedAlgebra (Cp p) A]
variable [Theta]

lemma frob_zpow_t [TLaws] (n : ℤ) :
    (frob p _ ^ n) (t p A .allPlus) = ((p : ℚ_[p]) ^ n) • t p A .allPlus := by
  rw [frob_zpow_apply, phi_t]

lemma frob_pow_t [TLaws] (n : ℕ) :
    (frob p _ ^ n) (t p A .allPlus) = p ^ n * t p A .allPlus := by
  rw [← zpow_natCast, frob_zpow_t, zpow_natCast, Algebra.smul_def, map_pow, map_natCast]

variable [Divisors] [Perfectoid p A]
local notation "r" => res p (Tilt p A) Region.unit.le_allPlus

lemma t_pow_dvd_allPlus (x : Bt p A .allPlus) (n : ℕ) :
    t p A .allPlus ^ n ∣ x ↔ ∀ i : ℤ, t p A .unit ^ n ∣ r ((frob p _ ^ i) x) := by
  rw [t_pow_dvd Region.full_allPlus]
  apply forall_congr' fun i => ?_
  rw [res_frob_zpow]
  exact ⟨fun h => h (zpow_pos (p_pos p) _), fun h _ => h⟩

omit [Theory] [Theta] [Divisors] in
lemma p_unit (p : ℕ) [Fact p.Prime] (X : Type*) [CommRing X] [Algebra ℚ_[p] X] :
    IsUnit (p : X) := by
  rw [← map_natCast (algebraMap ℚ_[p] X)]
  exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).map _

lemma t_pow_dvd_of_frob_pow (x : Bt p A .allPlus) {n d w : ℕ} (hd : 0 < d)
    (eig : (frob p _ ^ d) x = p^w * x)
    (h : ∀ i : ℕ, i < d → t p A .unit ^ n ∣ r ((frob p _ ^ i) x)) :
    t p A .allPlus ^ n ∣ x := by
  rw [t_pow_dvd_allPlus]
  let P (i : ℤ) := t p A .unit ^ n ∣ r ((frob p _ ^ i) x)
  have per : Function.Periodic P d := by
    intro i
    unfold P
    rw [zpow_add, zpow_natCast, AlgEquiv.mul_apply, eig, map_mul, map_pow, map_natCast,
      map_mul, map_pow, map_natCast, ((p_unit ..).pow w).dvd_mul_left]
  intro i
  have e := per.zsmul (i / d) (i % d)
  rw [smul_eq_mul, mul_comm, Int.emod_add_mul_ediv] at e
  change P i
  have hpos : (0 : ℤ) < d := by exact_mod_cast hd
  rw [e, ← Int.toNat_of_nonneg (Int.emod_nonneg i hpos.ne')]
  unfold P
  rw [zpow_natCast]
  exact h _ (by have := Int.emod_lt_of_pos i hpos; omega)

lemma t_pow_dvd_of_frob (x : Bt p A .allPlus) {n w : ℕ}
    (eig : frob p _ x = p^w * x)
    (h : t p A .unit ^ n ∣ r x) :
    t p A .allPlus ^ n ∣ x := by
  refine t_pow_dvd_of_frob_pow x (d := 1) (w := w) Nat.one_pos (by rwa [pow_one]) fun i hi => ?_
  rwa [show i = 0 by omega, pow_zero, AlgEquiv.one_apply]

/-- There are no sections after a negative twist. -/
lemma eq_zero_weight_lt [TLaws] (x : Bt p A .allPlus) {n d w : ℕ} (hd : 0 < d)
    (hw : w < d * n) (eig : (frob p _ ^ d) x = p^w * x)
    (h : ∀ i : ℕ, i < d → t p A .unit ^ n ∣ r ((frob p _ ^ i) x)) :
    x = 0 := by
  obtain ⟨y, rfl⟩ := t_pow_dvd_of_frob_pow x hd eig h
  rw [map_mul, map_pow, frob_pow_t, mul_pow, mul_comm ((p ^ d)^n : Bt p A .allPlus),
    mul_assoc, mul_left_comm (p^w : Bt p A .allPlus), ← pow_mul] at eig
  have eq := ((t_regular _).pow n).left eig
  by_contra hx
  have hy : y ≠ 0 := right_ne_zero_of_mul hx
  have he := congrArg (gauss 1) eq
  rw [gauss_pow_p_mul, gauss_pow_p_mul] at he
  refine he.not_lt ((mul_le_mul_of_nonneg_left (gauss_frob_pow_le one_pos d y)
    (pow_nonneg (inv_nonneg.mpr (p_pos p).le) _)).trans_lt ?_)
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr (p_pos p))
    (inv_lt_one_of_one_lt₀ (one_lt_p p)) hw) (gauss_pos _ hy)

end OAI.ArithmeticGeometry.Langlands.FF
