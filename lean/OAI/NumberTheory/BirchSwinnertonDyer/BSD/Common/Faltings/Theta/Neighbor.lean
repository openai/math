module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Neighbor lattice and its theta function
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Metric ComplexConjugate

/-- Local notation for the algebraic closure. -/
abbrev Ω := AlgebraicClosure ℚ

abbrev Aut := Ω ≃ₐ[ℚ] Ω

structure Base (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B C : Type) [AddCommGroup B] [AddCommGroup C] where
  exp : E →+ C
  emb : B →+ C
  surj : Function.Surjective exp
  inj : Function.Injective emb
  tors : ∀ n : ℕ, 0 < n → ∀ x, n • x = 0 → x ∈ range emb
  fin : ∀ n : ℕ, 0 < n → {x : B | n • x = 0}.Finite
  i : Ω →ₐ[ℚ] ℂ
  act : Aut → B ≃+ B
  one : ∀ b, act 1 b = b
  cov : ∃ r : ℝ, 0 < r ∧ cover exp.ker r
  int : ∀ x ∈ exp.ker, ∀ y ∈ exp.ker, χ x y = 1
  f : E → ℂ
  theta : IsTheta f
  per : ∀ d ∈ exp.ker, Period f d
  nz : f 0 ≠ 0

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {B C : Type} [AddCommGroup B] [AddCommGroup C]

abbrev Base.Λ (X : Base E B C) := X.exp.ker

lemma Base.mem (X : Base E B C) {x : E} : x ∈ X.Λ ↔ X.exp x = 0 := Iff.rfl

structure Shift (X : Base E B C) (p : Nat.Primes) where
  Z : Type
  [group : AddCommGroup Z]
  [finite : Fintype Z]
  t : Z → E
  δ : Z →+ C
  inj : Function.Injective δ
  lift : ∀ z, X.exp (t z) = δ z
  kill : ∀ z, (p : ℕ) • δ z = 0
  iso : ∀ z w, χ (t z) (t w) = 1

attribute [instance] Shift.group Shift.finite

variable {X : Base E B C} {p : Nat.Primes}

namespace Shift

variable (s : Shift X p)

/-- The neighbor lattice. -/
def D : AddSubgroup E where
  carrier := {d | X.exp d ∈ s.δ.range ∧ ∀ z, χ d (s.t z) = 1}
  zero_mem' := ⟨by rw [map_zero]; exact s.δ.range.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    constructor
    · rw [map_add]; exact s.δ.range.add_mem hx hy
    · intro; rw [χ_add_left, hx', hy', mul_one]
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    constructor
    · rw [map_neg]; exact s.δ.range.neg_mem hx
    · intro; rw [χ_neg_left, hx', inv_one]

lemma t_mem (z : s.Z) : s.t z ∈ s.D := ⟨⟨z,(s.lift z).symm⟩,s.iso z⟩

lemma out_mem {d : E} (hd : d ∈ s.D) : (p : ℕ) • d ∈ X.Λ := by
  obtain ⟨z,hz⟩ := hd.1
  rw [X.mem, map_nsmul, ← hz, s.kill]

lemma mem_of {d : E} (hd : d ∈ X.Λ) (h : ∀ z, χ d (s.t z) = 1) : d ∈ s.D :=
  ⟨⟨0,(map_zero _).trans hd.symm⟩,h⟩

lemma in_mem {d : E} (hd : d ∈ X.Λ) : (p : ℕ) • d ∈ s.D := by
  refine s.mem_of (X.Λ.nsmul_mem hd _) (fun z => ?_)
  rw [χ_nsmul_left, ← χ_nsmul_right]
  exact X.int _ hd _ (s.out_mem (s.t_mem z))

lemma integral {x y : E} (hx : x ∈ s.D) (hy : y ∈ s.D) : χ x y = 1 := by
  obtain ⟨z,hz⟩ := hx.1
  obtain ⟨w,hw⟩ := hy.1
  have h := X.int (x-s.t z) (by rw [X.mem,map_sub,s.lift,hz,sub_self])
    (y-s.t w) (by rw [X.mem,map_sub,s.lift,hw,sub_self])
  rwa [χ_sub_left,χ_comm (s.t z), (s.D.sub_mem hy (s.t_mem w)).2, inv_one, div_one,
    χ_sub_right, hx.2, div_one] at h

def c : ℂ := Real.sqrt (Fintype.card s.Z)

def g : E → ℂ := s.c⁻¹ • ∑ z : s.Z, T (s.t z) X.f

lemma c_sq : s.c ^ 2 = Fintype.card s.Z := by
  rw [c, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

lemma g_apply (x : E) : s.g x = s.c⁻¹ * ∑ z : s.Z, T (s.t z) X.f x := by
  rw [g,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]

lemma g_sq (x : E) : s.g x ^ 2 =
    (∑ z : s.Z, T (s.t z) X.f x)^2 / Fintype.card s.Z := by
  rw [s.g_apply, mul_pow, inv_pow, c_sq, div_eq_inv_mul]

/-- Arithmeticity property (A). -/
def Arith : Prop := ∀ (m : ℕ), 0 < m → ∀ b : B, (m^2) • b = 0 →
  ∃ α : Ω, IsIntegral ℤ α ∧ ∀ (σ : Aut) (Y : E), X.exp Y = X.emb (X.act σ b) →
    X.i (σ α) = s.g (((p:ℕ)*m) • Y) ^ 2

lemma theta : IsTheta s.g :=
  (IsTheta.sum _ _ (fun _ => X.theta.translate _)).scale _

private lemma same {x y : E} (hx : x ∈ s.D) (hy : y ∈ s.D) (he : X.exp x = X.exp y) :
    T x X.f = T y X.f := by
  have h : T (x-y) X.f = X.f := X.per _ (by rw [X.mem,map_sub,he,sub_self])
  have H := T_mul y (x-y) X.f
  rw [s.integral (s.D.sub_mem hx hy) hy, h, add_sub_cancel, one_smul] at H
  exact H.symm

lemma period {d : E} (hd : d ∈ s.D) : Period s.g d := by
  obtain ⟨z,hz⟩ := hd.1
  funext x
  rw [T, g_apply, g_apply, mul_left_comm, Finset.mul_sum (a := χ d x)]
  congr 1
  refine Finset.sum_equiv (Equiv.addLeft z) (by simp) (fun w _ => ?_)
  change T d (T (s.t w) X.f) x = T (s.t (z+w)) X.f x
  rw [T_mul, s.integral (s.t_mem _) hd, one_smul]
  rw [s.same (s.D.add_mem hd (s.t_mem w)) (s.t_mem (z+w))
    (by rw [map_add,s.lift,s.lift,map_add,hz])]

end Shift

def Base.regular (X : Base E B C) (p : Nat.Primes) :=
  ∀ x, (p:ℕ) • x ∈ X.Λ → (∀ y ∈ X.Λ, χ x y ^ 2 = 1) → x ∈ X.Λ

namespace Mean

variable (M : Mean E)

private def pair (f g : E → ℂ) := M.c (fun x => f x * conj (g x))

omit [InnerProductSpace ℂ E] in
private lemma pair_self (f : E → ℂ) : M.pair f f = M.mass f := by
  simp only [pair,mass,Complex.mul_conj,Complex.normSq_eq_norm_sq,c_real]

omit [InnerProductSpace ℂ E] in
private lemma pair_scale (f g : E → ℂ) (a b : ℂ) :
    M.pair (a • f) (b • g) = (a * conj b) * M.pair f g := by
  rw [pair,pair, ← M.c_mul]
  refine M.c_congr fun x => ?_
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  ring

omit [InnerProductSpace ℂ E] in
private lemma pair_sum {ι : Type} [Fintype ι] (f : ι → E → ℂ) :
    M.pair (∑ i, f i) (∑ i, f i) = ∑ i, ∑ j, M.pair (f i) (f j) := by
  simp only [pair, ← map_sum M.c]
  refine M.c_congr fun x => ?_
  rw [Finset.sum_apply,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_apply]

private lemma pair_T {f g : E → ℂ} (hf : IsTheta f) (hg : IsTheta g) (d : E) :
    M.pair (T d f) (T d g) = M.pair f g := by
  obtain ⟨a,ha⟩ := hf.bdd
  obtain ⟨b,hb⟩ := hg.bdd
  rw [pair, pair, ← M.c_trans d (fun x => f x * conj (g x))
    (fun x => norm_mul_le_of_le (ha x) ((Complex.norm_conj _).trans_le (hb x)))]
  refine M.c_congr fun x => ?_
  rw [T,T,map_mul, mul_mul_mul_comm, conj_χ, χ_comm x d, mul_inv_cancel₀ (χ_nonzero _ _),
    one_mul, add_comm]

end Mean

private lemma eigen (X : Base E B C) (x : E) {d : E} (hd : d ∈ X.Λ) :
    T d (T x X.f) = (χ x d ^ 2) • T x X.f := by
  have h := T_mul x d X.f
  rw [show T d X.f = X.f from X.per d hd] at h
  rw [T_mul, h, add_comm, smul_smul, χ_comm d x, sq, mul_assoc,
    mul_inv_cancel₀ (χ_nonzero _ _), mul_one]

namespace Shift

variable (s : Shift X p)

private lemma pair_ne (hr : X.regular p) (M : Mean E) {z w : s.Z} (hne : z ≠ w) :
    M.pair (T (s.t z) X.f) (T (s.t w) X.f) = 0 := by
  by_contra h
  suffices s.t z - s.t w ∈ X.Λ by
    rw [X.mem,map_sub,s.lift,s.lift,sub_eq_zero] at this
    exact hne (s.inj this)
  refine hr _ (s.out_mem (s.D.sub_mem (s.t_mem z) (s.t_mem w))) (fun d hd => ?_)
  have he := M.pair_T (X.theta.translate (s.t z)) (X.theta.translate (s.t w)) d
  rw [eigen X _ hd, eigen X _ hd, M.pair_scale, map_pow, conj_χ, χ_comm d,
    ← mul_pow, ← div_eq_mul_inv, ← χ_sub_left] at he
  exact mul_right_cancel₀ h (he.trans (one_mul _).symm)

lemma mass (hr : X.regular p) (M : Mean E) : M.mass s.g = M.mass X.f := by
  apply Complex.ofReal_injective
  rw [← M.pair_self, ← M.pair_self, g, M.pair_scale, M.pair_sum]
  have hd (z : s.Z) :
      ∑ w, M.pair (T (s.t z) X.f) (T (s.t w) X.f) = M.pair X.f X.f := by
    rw [Finset.sum_eq_single z, M.pair_T X.theta X.theta]
    · exact fun w _ hw => s.pair_ne hr M (Ne.symm hw)
    · simp
  simp only [hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [map_inv₀, show conj s.c = s.c by simp [c], ← sq, inv_pow, s.c_sq,
    inv_mul_cancel_left₀ (by exact_mod_cast (Fintype.card_pos (α := s.Z)).ne')]

end Shift

namespace Base

lemma mass_bounds (X : Base E B C) [FiniteDimensional ℂ E] :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ M : Mean E, M.mass X.f ∈ Icc a b := by
  obtain ⟨r,-,hc⟩ := X.cov
  obtain ⟨b,hb⟩ := X.theta.bdd
  obtain ⟨K,hK,h⟩ := sup_estimate E r
  have hn := norm_pos_iff.mpr X.nz
  have hbn := hn.trans_le (hb 0)
  exact ⟨‖X.f 0‖^2 / K, b^2, by positivity, by positivity, fun M =>
    ⟨(div_le_iff₀' hK).mpr (h M X.Λ _ hc X.theta X.per _), (M.mass_bounds _ hb).2⟩⟩

end Base

private lemma χ_sq (x y : E) : χ x y ^ 2 =
    Complex.exp ((↑(4 * alt x y):ℂ) * Complex.I) := by
  rw [χ_alt,sq, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma χ_sq_neg_one {x : E} (hx : x ≠ 0) : ∃ y, χ y x ^ 2 = -1 := by
  have hn := norm_pos_iff.mpr hx
  refine ⟨(Real.pi / (4 * ‖x‖^2)) • (Complex.I • x), ?_⟩
  rw [χ_sq, alt_smul, alt_I_self,
    show 4 * (Real.pi / (4 * ‖x‖^2) * ‖x‖^2) = Real.pi by field_simp,
    Complex.exp_pi_mul_I]

open Filter

lemma eventually_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < (p : ℕ) := by
  refine eventually_cofinite.mpr (((finite_Iic n).preimage Subtype.val_injective.injOn).subset ?_)
  exact fun _ h => not_lt.mp h

namespace Base

variable (X : Base E B C)

private def dual : AddSubgroup E where
  carrier := {x | ∀ d ∈ X.Λ, χ x d ^ 2 = 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy d hd
    rw [χ_add_left,mul_pow,hx d hd,hy d hd,mul_one]
  neg_mem' := by
    intro x hx d hd
    rw [χ_neg_left,inv_pow,hx d hd,inv_one]

private lemma dual_sep : ∃ ε, 0 < ε ∧ separated X.dual ε := by
  obtain ⟨r,hr,hc⟩ := X.cov
  refine ⟨1/(4*r), by positivity, fun x hx hne => ?_⟩
  rw [div_le_iff₀' (by positivity)]
  by_contra! h
  obtain ⟨y,hy⟩ := χ_sq_neg_one hne
  obtain ⟨d,hd,hdy⟩ := hc y
  let z := (↑(4 * alt (y-d) x):ℂ) * Complex.I
  have he : Complex.exp z = -1 := by
    rw [← χ_sq, χ_sub_left, χ_comm d, div_pow, inv_pow, hx d hd, hy, inv_one, div_one]
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
    rw [mul_assoc] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((abs_alt ..).trans
      (mul_le_mul_of_nonneg_right hdy (norm_nonneg _))) (by norm_num)) h
  have h' := Complex.norm_exp_sub_one_le hz.le
  rw [he] at h'
  norm_num at h'
  linarith

end Base

lemma finite_sep {Y : Type} [NormedAddCommGroup Y] [ProperSpace Y] {s : Set Y}
    {R ε : ℝ} (hε : 0 < ε) (bd : ∀ y ∈ s, ‖y‖ ≤ R)
    (sep : ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ < ε → x = y) : s.Finite := by
  obtain ⟨t,-,ht,h⟩ := (isCompact_closedBall (0:Y) R).finite_cover_balls (half_pos hε)
  have k (x : s) : ∃ y : t, dist (x:Y) y < ε/2 := by
    simpa using h (show (x:Y) ∈ closedBall 0 R by simpa using bd x x.property)
  choose f hf using k
  let := ht.fintype
  apply finite_coe_iff.mp
  refine Finite.of_injective f (fun x y he => Subtype.ext (sep _ x.property _ y.property ?_))
  rw [← dist_eq_norm_sub]
  apply lt_of_le_of_lt (dist_triangle_right _ _ (f x:Y))
  have hy := hf y
  rw [← he] at hy
  linarith [hf x]

namespace Base

lemma regular_eventually (X : Base E B C) [FiniteDimensional ℂ E] :
    ∀ᶠ p in cofinite, X.regular p := by
  let := FiniteDimensional.proper ℂ E
  obtain ⟨ε,he,hs⟩ := X.dual_sep
  obtain ⟨r,-,hc⟩ := X.cov
  let s := {x | x ∈ X.dual ∧ ‖x‖ ≤ r}
  have fin : s.Finite := finite_sep he (fun _ h => h.2) (by
    intro x hx y hy h
    by_contra hne
    exact h.not_ge (hs _ (X.dual.sub_mem hx.1 hy.1) (sub_ne_zero.mpr hne)))
  obtain ⟨N,hN⟩ := (fin.image (fun x => addOrderOf (X.exp x))).bddAbove
  filter_upwards [eventually_large N] with p hp x px hx
  obtain ⟨d,hd,h⟩ := hc x
  have hd' : d ∈ X.dual := by intro y hy; rw [X.int d hd y hy, one_pow]
  have hu : addOrderOf (X.exp (x-d)) ≤ N := hN ⟨_, ⟨X.dual.sub_mem hx hd', h⟩, rfl⟩
  rw [map_sub,X.mem.mp hd,sub_zero] at hu
  rw [X.mem,map_nsmul] at px
  rw [X.mem]
  by_contra hn
  let : Fact (Nat.Prime (p:ℕ)) := ⟨p.property⟩
  rw [addOrderOf_eq_prime px hn] at hu
  exact hp.not_ge hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Base
