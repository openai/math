module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Denominators
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Cutoff
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Weight
import OAI.RingTheory.Frobenius.SeparatingBasis
import OAI.RingTheory.Frobenius.PowerSeries

/-!
# Rescaling formal motions into the coordinate ring

A motion on the fraction field which is polynomial on a p-basis preserves
the coordinate ring after a nonzero rescaling of its parameter.

If `d` clears the Cartier coefficients and `b^(p-1)` clears the Taylor
coefficients on the digit monomials, scaling by `(b d²)^p` makes every
positive Taylor coefficient carry `A / d²` into `b A`. An elementary shift
in a p-basis belonging to `A` needs only the factor `d^(2p)`.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

@[expose] public section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion

open CartierFrame

variable {k K ι : Type*} [Field k] [Field K] [Algebra k K]
variable {A : Subalgebra k K} {x : ι → K} {d : K}

/-! ## Polynomial cutoffs -/

lemma taylor_pMonomial_eq_zero [Fintype ι] {p : ℕ} (σ : FormalMotion A) {d : ℕ}
    (cut : ∀ i (j : ℕ), d < j → σ.taylor j (x i) = 0)
    (e : ι → Fin p) (j) (hj : d * (Fintype.card ι * (p - 1)) < j) :
    σ.taylor j (pMonomial x e) = 0 := by
  refine (monomial_induction (fun n f => ∀ j, d * n < j → σ.taylor j f = 0)
    x ?_ (by simpa only [mul_one] using cut) ?_ e).elim
    (fun _ hn => hn.2 j (lt_of_le_of_lt (Nat.mul_le_mul_left d hn.1) hj))
  · intro j hj
    rw [mul_zero] at hj
    simp [hj.ne']
  · intro n m f g hf hg j hj
    rw [mul_add] at hj
    rw [σ.taylor_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨r, s⟩ hrs
    replace hrs : r + s = j := Finset.mem_antidiagonal.mp hrs
    by_cases hr : d * n < r
    · exact mul_eq_zero_of_left (hf r hr) _
    exact mul_eq_zero_of_right _ (hg s (by omega))

lemma IsShift.taylor_eq_zero_of_one_lt {σ : FormalMotion A} {i : ι} (h : σ.IsShift x i d)
    (l) (j : ℕ) (hj : 1 < j) : σ.taylor j (x l) = 0 := by
  by_cases hl : l = i
  · rw [hl, h.taylor_move (by omega), ite_eq_right hj.ne']
  exact h.taylor_fix hl (by omega)

/-- Test a uniform motion margin on a shift: the only possibly nonzero term is explicit. -/
lemma IsShift.taylor_le {σ : FormalMotion A} {i : ι}
    {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {v : LogValuation K Γ} {c b : Γ} (h : σ.IsShift x i d)
    (bound : v d + ↑(c + b) ≤ v (x i)) (l) (j : ℕ) (hj : 0 < j) :
    v (σ.taylor j (x l)) + ↑(j • c + b) ≤ v (x l) := by
  by_cases hl : l = i
  · rw [hl, h.taylor_move hj]
    split
    · rename_i hj
      rwa [hj, one_smul]
    · simp
  simp [h.taylor_fix hl hj]

/-! ## Rescaling -/

open PowerSeries

local notation "p" => ringChar k
local notation "Gen" => FormalMotion (⊤ : Subalgebra k K)

private lemma rescale_C (q a : K) : rescale q (C a) = C a := by
  ext j
  rw [coeff_rescale, coeff_C]
  cases j <;> simp

private lemma exists_rescale_generic (σ : Gen) (q : K) :
    ∃ τ : Gen, ∀ f, τ.series f = rescale q (σ.series f) := by
  let m := (rescale q).comp σ.series.toRingHom
  refine ⟨⟨⟨m, ?_⟩, ?_, fun _ _ _ => trivial⟩, fun _ => rfl⟩
  · intro a
    change rescale _ (σ.series _) = _
    rw [σ.series_algebraMap, rescale_C, PowerSeries.algebraMap_apply]
  · intro f
    change constantCoeff (rescale _ (σ.series _)) = _
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale]
    simp

variable [Finite ι] [Fact (ringChar k).Prime] [CharP K (ringChar k)]
variable {hx : IsPBasis (ringChar k) x} {b : K}

private lemma exists_rescale (σ : Gen) (hc : IsDenominator A hx d) (md : d ∈ A)
    (mb : b ∈ A) (hb : b ≠ 0)
    (mon : ∀ (e : ι → Fin p) j, b ^ (p - 1) * σ.taylor j (pMonomial x e) ∈ A) :
    ∃ τ : FormalMotion A, ∀ f, τ.series f = rescale ((b * d ^ 2) ^ p) (σ.series f) := by
  let q := (b * d ^ 2) ^ p
  have mq : q ∈ A := pow_mem (mul_mem mb (pow_mem md _)) _
  have hp : 2 ≤ p := (Fact.out : (ringChar k).Prime).two_le
  obtain ⟨τ, scale⟩ := exists_rescale_generic σ q
  suffices ∀ j, 0 < j → ∀ f, d ^ 2 * f ∈ A → τ.taylor j f * b⁻¹ ∈ A by
    refine ⟨⟨τ.series, τ.initial, ?_⟩, scale⟩
    intro j f hf
    change τ.taylor j f ∈ A
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rwa [τ.taylor_zero]
    rw [← inv_mul_cancel_right₀ hb (τ.taylor j f)]
    exact mul_mem (this j hj f (mul_mem (pow_mem md _) hf)) mb
  intro j
  induction j using Nat.strong_induction_on with | h j ih =>
  intro hj f hf
  let := Fintype.ofFinite (ι → Fin p)
  rw [← hx.pSum_coeff f, pSum_eq, map_sum, Finset.sum_mul]
  refine sum_mem fun e _ => ?_
  rw [τ.taylor_mul, Finset.sum_mul]
  refine sum_mem ?_
  rintro ⟨r, s⟩ hrs
  replace hrs : r + s = j := Finset.mem_antidiagonal.mp hrs
  dsimp only
  rw [τ.taylor_apply s, scale, coeff_rescale, ← σ.taylor_apply]
  have be : b ^ (p - 1) * b = b ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have me := hc.sq_mul_coeff_mem md hf e
  have mem_eq {x y : K} (e : x = y) (hy : y ∈ A) : x ∈ A := e.symm ▸ hy
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- Positive power of q clears the denominators.
    rw [τ.taylor_zero]
    refine mem_eq ?_
      (mul_mem (pow_mem me p)
        (mul_mem (pow_mem mq (s - 1)) (mon e s)))
    apply mul_right_cancel₀ hb
    rw [inv_mul_cancel_right₀ hb, show q ^ s = q ^ (s - 1) * q by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    unfold q
    rw [mul_pow (d ^ 2), mul_pow b, ← be]
    ring
  · -- Recurse at a lower positive order r/p.
    rw [τ.taylor_char_pow]
    split
    · rename_i hdiv
      have pos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr hdiv) (by omega)
      have smaller : r / p < j := (Nat.div_lt_self hr hp).trans_le (by omega)
      refine mem_eq ?_
        (mul_mem (pow_mem (ih _ smaller pos _ me) p) (mul_mem (pow_mem mq s) (mon e s)))
      apply mul_right_cancel₀ hb
      rw [inv_mul_cancel_right₀ hb]
      conv_lhs =>
        rw [← inv_mul_cancel_right₀ hb (τ.taylor _ _), mul_pow, ← be]
      ring
    · rw [zero_mul, zero_mul]
      exact zero_mem _

variable [PerfectField k]

/-- Rescale a motion polynomial on a p-basis so that it preserves the coordinate ring. -/
lemma exists_rescaling (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    (hx : IsPBasis p x) (σ : Gen) {d : ℕ}
    (cut : ∀ i (j : ℕ), d < j → σ.taylor j (x i) = 0) :
    ∃ (q : K) (τ : FormalMotion A), q ≠ 0 ∧ ∀ j f, τ.taylor j f = σ.taylor j f * q ^ j := by
  obtain ⟨a, ma, ha, hc⟩ := exists_denominator A hx
  let := Fintype.ofFinite ι
  let N := d * (Fintype.card ι * (p - 1))
  let F (ij : (ι → Fin p) × Fin (N + 1)) := σ.taylor ij.2.val (pMonomial x ij.1)
  obtain ⟨b, mb, hb, h⟩ := exists_common_denominator A (Set.finite_range F)
  have mon (e : ι → Fin p) j : b ^ (p - 1) * σ.taylor j (pMonomial x e) ∈ A := by
    by_cases hj : N < j
    · rw [σ.taylor_pMonomial_eq_zero cut e j hj, mul_zero]
      exact zero_mem _
    have hp : 2 ≤ p := (Fact.out : (ringChar k).Prime).two_le
    rw [show p - 1 = p - 2 + 1 by omega, pow_succ, mul_assoc]
    exact mul_mem (pow_mem mb _) (h _ ⟨(e, ⟨j, by omega⟩), rfl⟩)
  obtain ⟨τ, scale⟩ := exists_rescale σ hc ma mb hb mon
  refine ⟨(b * a ^ 2) ^ p, τ, pow_ne_zero _ (mul_ne_zero hb (pow_ne_zero _ ha)), fun j f => ?_⟩
  rw [taylor_apply, scale, coeff_rescale, taylor_apply, mul_comm]

/-! ## Elementary shifts -/

private lemma exists_top_shift (hx : IsPBasis p x) (i : ι) (q : K) :
    ∃ σ : FormalMotion (⊤ : Subalgebra k K), σ.IsShift x i q := by
  classical
  let y l : PowerSeries K := C (x l) + if l = i then C q * X else 0
  obtain ⟨σ, ⟨ini, move⟩, _⟩ :=
    hx.existsUnique_powerSeriesLift (RingHom.id K) y (by intro l; by_cases hl : l = i <;> simp [y, hl])
  have comm (a : k) : σ (algebraMap k K a) = algebraMap k (PowerSeries K) a := by
    rw [powerSeries_apply_of_perfect p, ini, PowerSeries.algebraMap_apply]
    rfl
  let s : FormalMotion (⊤ : Subalgebra k K) :=
    ⟨⟨σ, comm⟩, ini, fun _ _ _ => trivial⟩
  have smove l : s.series (x l) = y l := move l
  exact ⟨s, ⟨by simp [smove, y], fun l hl => by simp [smove, y, hl]⟩⟩

/-- Shifting a basis coordinate by `d^(2p) X` preserves the ring when `d`
clears the Cartier coefficients and the coordinates lie in the ring. -/
lemma exists_shift_of_denominator (hc : IsDenominator A hx d) (md : d ∈ A)
    (mx : ∀ i, x i ∈ A) (i : ι) :
    ∃ σ : FormalMotion A, σ.IsShift x i (d ^ (2 * p)) := by
  obtain ⟨σ, h⟩ := exists_top_shift hx i 1
  let := Fintype.ofFinite ι
  have mon (e : ι → Fin p) : ∀ j, (1 : K) ^ (p - 1) * σ.taylor j (pMonomial x e) ∈ A := by
    simp only [one_pow, one_mul]
    refine (monomial_induction (fun _ f => ∀ j, σ.taylor j f ∈ A) x ?_ ?_ ?_ e).elim
      (fun _ h => h.2)
    · intro j; by_cases hj : j = 0 <;> simp [hj]
    · intro l j
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [σ.taylor_zero]; exact mx _
      by_cases hl : l = i
      · rw [hl, h.taylor_move hj]
        split <;> simp
      rw [h.taylor_fix hl hj]
      exact zero_mem _
    · intro _ _ f g hf hg j
      rw [σ.taylor_mul]
      exact sum_mem fun _ _ => mul_mem (hf _) (hg _)
  obtain ⟨τ, scale⟩ := exists_rescale σ hc md (one_mem A) one_ne_zero mon
  simp only [one_mul, ← pow_mul] at scale
  refine ⟨τ, ⟨?_, ?_⟩⟩
  · rw [scale, h.move, map_one, one_mul, map_add, rescale_C, rescale_X]
  · intro l hl
    rw [scale, h.fix _ hl, rescale_C]

/-- Each coordinate of a p-basis admits a nonzero shift preserving the ring. -/
lemma exists_shift (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    (hx : IsPBasis p x) (i : ι) :
    ∃ (σ : FormalMotion A) (d : K), d ≠ 0 ∧ σ.IsShift x i d := by
  obtain ⟨σ, h⟩ := exists_top_shift hx i 1
  obtain ⟨q, τ, hq, hc⟩ := σ.exists_rescaling A hx h.taylor_eq_zero_of_one_lt
  have scale f : τ.series f = rescale q (σ.series f) := by
    ext j
    rw [coeff_rescale, ← τ.taylor_apply, ← σ.taylor_apply, hc, mul_comm]
  refine ⟨τ, q, hq, ⟨?_, ?_⟩⟩
  · rw [scale, h.move, map_one, one_mul, map_add, rescale_C, rescale_X]
  · intro l hl
    rw [scale, h.fix _ hl, rescale_C]

omit [PerfectField k] in
/-- A nonconstant motion has a nonvanishing positive Taylor order on the p-basis. -/
lemma exists_nonzero_taylor_on_basis (σ : FormalMotion A) (hx : IsPBasis p x)
    (h : ∃ j : ℕ, 0 < j ∧ ∃ f, σ.taylor j f ≠ 0) :
    ∃ (i : ι) (j : ℕ), 0 < j ∧ σ.taylor j (x i) ≠ 0 := by
  by_contra! hy
  have self : σ.series.toRingHom = C := by
    refine hx.spanning.powerSeries_ext (fun f => ?_) (fun i => ?_)
    · rw [constantCoeff_C]
      exact σ.initial _
    · ext j
      change σ.taylor j _ = _
      rw [coeff_C]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      rw [ite_eq_right hj.ne', hy i j hj]
  obtain ⟨j, hj, f, h⟩ := h
  have cf : σ.series f = C f := DFunLike.congr_fun self f
  apply h
  rw [σ.taylor_apply, cf, coeff_C, ite_eq_right hj.ne']

omit [CharP K (ringChar k)] in
lemma isAlgebraic_of_cutoff (σ : FormalMotion A) [Algebra.FiniteType k A] [IsFractionRing A K]
    (hx : IsPBasis p x) {d : ℕ}
    (cut : ∀ i (j : ℕ), d < j → σ.taylor j (x i) = 0) : σ.IsAlgebraic := by
  have : Algebra.EssFiniteType A K :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A K
  exact isAlgebraic_of_adjoin x (hx.isTranscendenceBasis k).isAlgebraic (fun i => ⟨d, cut i⟩)

end OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion
