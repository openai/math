module
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import OAI.NumberTheory.HeckeWeil.Interp.Common

/-!
# Integral boxes
-/

@[expose] public section
noncomputable section

open NumberField Real
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Tile
variable {K : Type} [Field K] [NumberField K]

/-- Integral basis indices. -/
abbrev I (K : Type) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)

variable (K)

lemma card_I : Fintype.card (I K) = Module.finrank ℚ K :=
  (Module.finrank_eq_card_basis (integralBasis K)).symm

/-- Integral basis coordinates. -/
def coord : 𝓞 K ≃+ (I K → ℤ) :=
  (RingOfIntegers.basis K).equivFun.toAddEquiv

/-- Minkowski embedding. -/
def arch : 𝓞 K →+* mixedEmbedding.mixedSpace K :=
  (mixedEmbedding K).comp (algebraMap (𝓞 K) K)

/-- Same basis over ℝ. -/
def lin : mixedEmbedding.mixedSpace K ≃L[ℝ] (I K → ℝ) :=
  (mixedEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv

lemma lin_arch (x : 𝓞 K) (i) :
    lin K (arch K x) i = coord K x i := by
  change (mixedEmbedding.latticeBasis K).equivFun (mixedEmbedding K (algebraMap _ K x)) _ =
    ((RingOfIntegers.basis K).equivFun x i : ℝ)
  rw [Module.Basis.equivFun_apply, mixedEmbedding.latticeBasis_repr_apply,
    integralBasis_repr_apply]
  simp

variable {K}

lemma norm_arch_le (x : 𝓞 K) (r : ℝ) :
    ‖arch K x‖ ≤ r ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ r := by
  change ‖mixedEmbedding K ↑x‖ ≤ _ ↔ _
  simp only [mixedEmbedding.norm_eq_sup'_normAtPlace, mixedEmbedding.normAtPlace_apply,
    Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  constructor
  · exact fun h σ => h (InfinitePlace.mk σ)
  · intro h w; rw [← InfinitePlace.norm_embedding_eq]; apply h

variable (K)

/-- Coordinate distortion. -/
def cd : ℝ :=
  max 1 (max ‖(lin K).toContinuousLinearMap‖ ‖(lin K).symm.toContinuousLinearMap‖)

lemma one_le_cd : 1 ≤ cd K := le_max_left ..

lemma cd_pos : 0 < cd K := zero_lt_one.trans_le (one_le_cd K)

variable {K}

lemma coord_le (x : 𝓞 K) (i) :
    |(coord K x i : ℝ)| ≤ cd K * ‖arch K x‖ := by
  rw [← lin_arch, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans (((lin K).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (norm_nonneg _)))

lemma arch_le_coord (x : 𝓞 K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |(coord K x i : ℝ)| ≤ r) :
    ‖arch K x‖ ≤ cd K * r := by
  rw [← (lin K).symm_apply_apply (arch K x)]
  exact ((lin K).symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul ((le_max_right ..).trans (le_max_right ..))
      ((pi_norm_le_iff_of_nonneg hr).mpr fun i => by rw [lin_arch]; exact h i)
      (norm_nonneg _) (cd_pos K).le)

/-- Letter group of the box register. -/
abbrev Box (K : Type) [Field K] [NumberField K] (n : ℕ) := I K → ZMod n

/-- Project coordinates mod the side. -/
def code (K : Type) [Field K] [NumberField K] (n : ℕ) : 𝓞 K →+ Box K n where
  toFun x i := coord K x i
  map_zero' := by ext i; simp
  map_add' := by intros; ext i; simp

variable {n m : ℕ}

lemma code_apply (x : 𝓞 K) (i) : code K n x i = coord K x i := rfl

/-- Centered representatives. -/
def read (a : Box K n) : 𝓞 K :=
  (coord K).symm fun i => (a i).valMinAbs

@[simp] lemma coord_read (a : Box K n) (i) :
    coord K (read a) i = (a i).valMinAbs :=
  congrFun ((coord K).apply_symm_apply _) _

@[simp] lemma code_read (a : Box K n) : code K n (read a) = a := by
  ext; rw [code_apply, coord_read, ZMod.coe_valMinAbs]

lemma read_inj : Function.Injective (read : Box K n → _) :=
  (show Function.LeftInverse (code K n) read from code_read).injective

@[simp] lemma read_zero : read (0 : Box K n) = 0 := by
  apply (coord K).injective; ext i; simp [ZMod.valMinAbs_zero]

variable [NeZero n]

lemma log_card_box : log (Nat.card (Box K n)) = absDeg K * log n := by
  simp [Box, Nat.card_eq_fintype_card, ZMod.card, card_I, log_pow, absDeg]

lemma coord_read_le (a : Box K n) (i) : |(coord K (read a) i : ℝ)| ≤ n / 2 := by
  rw [coord_read, le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  rw [mul_comm, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast (Nat.le_div_two_iff_mul_two_le.mp (a i).natAbs_valMinAbs_le)

lemma arch_read_le (a : Box K n) : ‖arch K (read a)‖ ≤ cd K * (n / 2) :=
  arch_le_coord _ (by positivity) (coord_read_le a)

lemma read_code (x : 𝓞 K) (h : ∀ i, |(coord K x i : ℝ)| < n / 2) :
    read (code K n x) = x := by
  apply (coord K).injective
  ext i
  rw [coord_read, ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩
  · exact_mod_cast show -(n : ℝ) < coord K x i * 2 by linarith [(abs_lt.mp (h i)).1]
  · exact_mod_cast show (coord K x i : ℝ) * 2 ≤ n by linarith [(abs_lt.mp (h i)).2]

lemma read_code_up [NeZero m] (h : n ≤ m) (a : Box K n) :
    read (code K m (read a)) = read a := by
  rcases h.eq_or_lt with rfl | lt
  · rw [code_read]
  · exact read_code _ fun i =>
      (coord_read_le a i).trans_lt (by gcongr)

omit [NeZero n] in
lemma code_ker {x : 𝓞 K} (h : code K n x = 0) :
    ∃ y, x = n • y := by
  choose z hz using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (show (coord K x i : ZMod n) = 0 from congrFun h i)
  refine ⟨(coord K).symm z, (coord K).injective ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  ext i; rw [Pi.smul_apply, nsmul_eq_mul, hz i]

/-- Decoding additive up to a carry in a side-independent alphabet. -/
lemma carry (a b : Box K n) :
    ∃ c : Box K 4, read (a + b) - read a - read b = n • read c := by
  obtain ⟨y, hy⟩ := code_ker (x := read (a + b) - read a - read b) (n := n) (by simp)
  refine ⟨code K 4 y, ?_⟩
  rw [read_code y, hy]
  intro i
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ n)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← Int.cast_natCast, ← Int.cast_mul,
    ← nsmul_eq_mul, ← Pi.smul_apply, ← map_nsmul, ← hy]
  simp only [map_sub, Pi.sub_apply, Int.cast_sub, Int.cast_natCast]
  refine (abs_sub _ _).trans_lt ((add_le_add
    ((abs_sub _ _).trans (add_le_add (coord_read_le _ _) (coord_read_le _ _)))
      (coord_read_le _ _)).trans_lt ?_)
  push_cast
  linarith [show (0 : ℝ) < n by exact_mod_cast NeZero.pos n]

omit [NeZero n] in
/-- Read cyclic quotients exactly for suitable sides. -/
lemma quotient (f : 𝓞 K →+ ZMod m) (h : m ∣ n) :
    ∃ r : Box K n →+ ZMod m, (∀ x, r (code K n x) = f x) ∧ (∀ a, f (read a) = r a) := by
  have hker : (code K n).ker ≤ f.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := code_ker hx
    change f _ = 0
    rw [map_nsmul, nsmul_eq_mul, (CharP.cast_eq_zero_iff _ m _).mpr h, zero_mul]
  have H := (code K n).liftOfRightInverse_comp read code_read ⟨f, hker⟩
  refine ⟨(code K n).liftOfRightInverse read code_read ⟨f, hker⟩, DFunLike.congr_fun H, ?_⟩
  intro a
  simpa only [AddMonoidHom.coe_comp, Function.comp_apply, code_read] using
    (DFunLike.congr_fun H (read a)).symm

end OAI.NumberTheory.HeckeWeil.Tile
