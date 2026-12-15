module
public import OAI.NumberTheory.Beal.LocalModel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel

open Cone Filter Polynomial
open scoped Classical

namespace Construction

private theorem primitive {B : Type} [Field B] [CharZero B] {x : B}
    (hx : IsAlgebraic ℚ x) :
    ∃ f : ℤ[X], f.IsPrimitive ∧ aeval x f = 0 := by
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨f, hn, he⟩ := hx.restrictScalars ℤ
  refine ⟨f.primPart, f.isPrimitive_primPart, ?_⟩
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  exact (mul_eq_zero.mp he).resolve_left
    (Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hn))

private theorem integral_of_primitive {R : Type} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hr : (p : R) = 0) {x : R} {f : ℤ[X]}
    (hf : f.IsPrimitive) (he : aeval x f = 0) :
    IsIntegral ℤ x := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have hx : IsAlgebraic (ZMod p) x := by
    refine ⟨f.map (algebraMap ℤ (ZMod p)), ?_, by rw [aeval_map_algebraMap, he]⟩
    intro h
    refine (Nat.prime_iff_prime_int.mp hp).not_isUnit (hf _ ((C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using congrArg (fun g : (ZMod p)[X] => g.coeff i) h
  exact isIntegral_trans x hx.isIntegral

section

variable {B : Type} [Field B] (p : Nat.Primes) (P : PriceAt B)
variable {S : Subring B}

private def ball (hS : S ≤ P.int) (n : ℕ) : Ideal S where
  carrier := {x | P.av x ≤ P.av p.val ^ n}
  add_mem' {x y} hx hy := (P.ultra (x : B) y).trans (max_le hx hy)
  zero_mem' := (map_zero P.av).le.trans (pow_nonneg (P.av.nonneg _) _)
  smul_mem' r x hx := (map_mul P.av (r : B) x).le.trans <|
    (mul_le_of_le_one_left (P.av.nonneg _) (hS r.property)).trans hx

private abbrev RingAt (hS : S ≤ P.int) (n : ℕ) := S ⧸ ball p P hS n

private abbrev π (hS : S ≤ P.int) (n : ℕ) : S →+* RingAt p P hS n :=
  Ideal.Quotient.mk (ball p P hS n)

private theorem aeval_zero (hS : S ≤ P.int) (n : ℕ) (x : S) (f : ℤ[X]) :
    aeval (π p P hS n x) f = 0 ↔ P.av (aeval (x : B) f) ≤ P.av p.val ^ n := by
  change aeval ((π p P hS n).toIntAlgHom x) f = 0 ↔
    P.av (aeval (S.subtype.toIntAlgHom x) f) ≤ _
  rw [aeval_algHom_apply, aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem

private theorem cast_pow (hS : S ≤ P.int) (n : ℕ) :
    ((p.val ^ n : ℕ) : RingAt p P hS n) = 0 := by
  rw [← map_natCast (π p P hS n)]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change P.av (((p.val ^ n : ℕ) : S) : B) ≤ P.av p.val ^ n
  simp

private def scalars : Subring B :=
  ((integralClosure ℤ (RingAt p P le_rfl 1)).toSubring.comap (π p P le_rfl 1)).map
    P.int.subtype

private theorem scalars_le_int : scalars p P ≤ P.int := by
  rintro x ⟨x, -, rfl⟩
  exact x.property

private theorem alg_mem [CharZero B] {x : B}
    (hx : P.av x ≤ 1) (ha : IsAlgebraic ℚ x) :
    x ∈ scalars p P := by
  obtain ⟨f, hf, he⟩ := primitive ha
  let y : P.int := ⟨x, hx⟩
  have hzero : (p.val : RingAt p P le_rfl 1) = 0 := by
    simpa using cast_pow p P le_rfl 1
  refine ⟨y, integral_of_primitive p.property hzero (x := π p P le_rfl 1 y) hf ?_, rfl⟩
  refine (aeval_zero p P le_rfl 1 y f).mpr ?_
  change P.av (aeval x f) ≤ _
  rw [he, map_zero]
  exact pow_nonneg (P.av.nonneg _) _

private theorem lt_mem [CharZero B] {x : B}
    (hx : P.av x < 1) : x ∈ scalars p P := by
  have hp := P.av.pos (Nat.cast_ne_zero.mpr p.property.ne_zero)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp hx
  let y : P.int := ⟨x, hx.le⟩
  refine ⟨y, ?_, rfl⟩
  change IsIntegral ℤ (π p P le_rfl 1 y)
  refine ⟨X ^ k, monic_X_pow _, ?_⟩
  refine (aeval_zero p P le_rfl 1 y (X ^ k)).mpr ?_
  simpa using hk.le

private theorem integral (hS : S ≤ P.int) (h : S ≤ scalars p P)
    (n : ℕ) (x : S) : IsIntegral ℤ (π p P hS n x) := by
  obtain ⟨y, hy, he⟩ := h x.property
  change (y : B) = x at he
  change IsIntegral ℤ (π p P le_rfl 1 y) at hy
  obtain ⟨f, hf, hy⟩ := hy
  have hh := (aeval_zero p P le_rfl 1 y f).mp hy
  rw [pow_one, he] at hh
  refine ⟨f ^ n, hf.pow _, ?_⟩
  refine (aeval_zero p P hS n x (f ^ n)).mpr ?_
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (P.av.nonneg _) hh n

private theorem finite_of_cover {R T : Type} [CommRing R] [CommRing T]
    [Algebra.FiniteType ℤ T] (f : T →+* R) (hf : Function.Surjective f)
    (hint : ∀ x, IsIntegral ℤ (f x))
    (n : ℕ) (hn : n ≠ 0) (hr : (n : R) = 0) : Finite R := by
  have hI : Algebra.IsIntegral ℤ R := by
    constructor
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact hint y
  have hF : Module.Finite ℤ R := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨hI, Algebra.FiniteType.of_surjective f.toIntAlgHom hf⟩
  let : NeZero n := ⟨hn⟩
  let : Algebra (ZMod n) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod n) R
  exact Module.finite_of_finite (ZMod n)

private theorem finite (hS : S ≤ P.int) (h : S ≤ scalars p P)
    [Algebra.FiniteType ℤ S] (n : ℕ) :
    Finite (RingAt p P hS n) :=
  finite_of_cover (π p P hS n) Ideal.Quotient.mk_surjective
    (integral p P hS h n) _ (pow_ne_zero n p.property.ne_zero)
    (cast_pow p P hS n)

private theorem finiteType_closure {s : Set B} (hs : s.Finite) :
    Algebra.FiniteType ℤ (Subring.closure s) :=
  (Subalgebra.fg_iff_finiteType _).mp
    (Subalgebra.fg_def.mpr ⟨s, hs, Algebra.adjoin_int s⟩)

end
end Construction

open Construction

variable {B : Type} [Field B] [CharZero B]

theorem exists_of_price (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    ∃ L : LocalModel B p, L.toPriceAt = P ∧ ∀ x ∈ base, x ∈ L.O → ∀ i, x ∈ L.S i := by
  let O := scalars p P
  let s (i : ι B) := ((base : Set B) ∪ ((fun f : ℕ → B => f (prec i)) '' i.2)) ∩ O
  have hs (i) : (s i).Finite :=
    (base.finite_toSet.union (i.2.finite_toSet.image _)).inter_of_left _
  let S (i) := Subring.closure (s i)
  have hO (i) : S i ≤ O := Subring.closure_le.mpr fun _ h => h.2
  have hS (i) : S i ≤ P.int := (hO i).trans (scalars_le_int p P)
  have hft (i) : Algebra.FiniteType ℤ (S i) := finiteType_closure (hs i)
  have hev : ∀ (x : ℕ → B), (∀ n, x n ∈ O) → ∀ᶠ i in U B, x (prec i) ∈ S i := by
    intro x hx
    filter_upwards [eventually_ge_mem 0 {x}] with i hi
    exact Subring.subset_closure
      ⟨Or.inr ⟨x, hi.2 (Finset.mem_singleton_self x), rfl⟩, hx _⟩
  let L : LocalModel B p := {
    toPriceAt := P
    av_p_lt := hp
    hasQbar := halg
    O := O
    O_le_int := scalars_le_int p P
    mem_O_of_lt := lt_mem p P
    mem_O_of_alg := alg_mem p P
    S := S
    S_le_O := hO
    eventually_mem_S_seq := hev
    R := fun i => RingAt p P (hS i) (prec i)
    finite := fun i => Construction.finite p P (hS i) (hO i) _
    π := fun i => Construction.π p P (hS i) _
    π_surj := fun _ => Ideal.Quotient.mk_surjective
    π_eq_zero := fun _ => Ideal.Quotient.eq_zero_iff_mem }
  exact ⟨L, rfl, fun _ hx ho _ => Subring.subset_closure ⟨Or.inl hx, ho⟩⟩

/-- Copy to keep definitional equality of underlying ordinary price. -/
def withPrice {p : Nat.Primes} (L : LocalModel B p) (P : PriceAt B) (h : L.toPriceAt = P) :
    LocalModel B p :=
  { L with
    toPriceAt := P
    av_p_lt := by subst P; exact L.av_p_lt
    O_le_int := by subst P; exact L.O_le_int
    mem_O_of_lt := by subst P; exact L.mem_O_of_lt
    mem_O_of_alg := by subst P; exact L.mem_O_of_alg
    π_eq_zero := by subst P; exact L.π_eq_zero }

/-- Construct inner laboratory above any price over `p`. -/
def make (p : Nat.Primes) (P : PriceAt B) (hp : P.av p.val < 1)
    (halg : Nonempty (AlgebraicClosure ℚ →+* B)) (base : Finset B) :
    LocalModel B p :=
  (exists_of_price p P hp halg base).choose.withPrice P
    (exists_of_price p P hp halg base).choose_spec.1

theorem mem_make {p : Nat.Primes} {P : PriceAt B} {hp : P.av p.val < 1}
    {halg : Nonempty (AlgebraicClosure ℚ →+* B)} {base : Finset B} {x : B} (hx : x ∈ base)
    (ho : x ∈ (make p P hp halg base).O) (i : ι B) :
    x ∈ (make p P hp halg base).S i :=
  (exists_of_price p P hp halg base).choose_spec.2 _ hx ho i

end OAI.NumberTheory.Beal.LocalModel
