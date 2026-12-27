module
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal changes of inverse square roots

Calculus lemma, no coefficient field needed: effect of changing the input of
an inverse square root at high order. Used in the maximization argument for
auxiliary jets and in producing requested low-order jets at a cusp.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen
open PowerSeries

variable {R : Type*} [CommRing R]

/-- Inverse square root, normalized for input with constant coefficient 1. -/
structure IsRoot (q f : R⟦X⟧) : Prop where
  one : constantCoeff f = 1
  square : q * f ^ 2 = 1

variable {q q' f f' : R⟦X⟧} {n : ℕ}

lemma IsRoot.start (h : IsRoot q f) : constantCoeff q = 1 := by
  simpa [h.one] using congrArg constantCoeff h.square

theorem root_ex [Algebra ℚ R] (hq : constantCoeff q = 1) :
    ∃ f, IsRoot q f := by
  let b := binomialSeries R (-1/2:ℚ)
  have bb : (1 + X) * b ^ 2 = 1 := by
    have h : binomialSeries R (1:ℚ) = 1 + X := by
      simpa using binomialSeries_nat (A := R) (R := ℚ) 1
    rw [← h, pow_two, ← binomialSeries_add, ← binomialSeries_add]
    norm_num
  have h0 : constantCoeff (q-1) = 0 := by simp [hq]
  have hs := HasSubst.of_constantCoeff_zero' h0
  let e : R⟦X⟧ →ₐ[R] R⟦X⟧ := substAlgHom hs
  have eX : e X = q-1 := substAlgHom_X hs
  refine ⟨e b, ?_, ?_⟩
  · suffices constantCoeff (e (b-1)) = 0 by simpa [sub_eq_zero] using this
    unfold e
    rw [coe_substAlgHom]
    apply constantCoeff_subst_eq_zero h0 (b-1)
    simp [b, binomialSeries_constantCoeff]
  · simpa [eX] using congrArg e bb

variable [Algebra ℚ R]

/-- Formal inverse root — usable for inputs with constant coefficient one. -/
def root (q : R⟦X⟧) : R⟦X⟧ := by
  classical
  exact if h : constantCoeff q = 1 then (root_ex h).choose else 0

theorem isRoot (hq : constantCoeff q = 1) : IsRoot q (root q) := by
  simpa [root, hq] using (root_ex hq).choose_spec

/-- Error estimate against a trial solution. -/
lemma IsRoot.dvd_sub_iff (h : IsRoot q f) (he : constantCoeff f' = 1) (x : R⟦X⟧) :
    x ∣ f - f' ↔ x ∣ q * f' ^ 2 - 1 := by
  have u : IsUnit (q * (f + f')) := by
    rw [isUnit_iff_constantCoeff, map_mul, map_add, he, h.one, h.start, one_mul]
    exact_mod_cast (isUnit_iff_ne_zero.mpr (by norm_num : (1+1:ℚ) ≠ 0)).map (algebraMap ℚ R)
  rw [← u.neg.dvd_mul_left]
  have : -(q * (f + f')) * (f - f') = q * f' ^ 2 - 1 := by
    rw [← h.square]
    ring
  rw [this]

lemma IsRoot.unique (h : IsRoot q f) (h' : IsRoot q f') : f = f' := by
  rw [← sub_eq_zero, ← zero_dvd_iff, h.dvd_sub_iff h'.one, h'.square]
  simp

lemma IsRoot.eq_root (h : IsRoot q f) : f = root q := h.unique (isRoot h.start)

omit [Algebra ℚ R] in
lemma IsRoot.map {S : Type*} [CommRing S] (h : IsRoot q f) (g : R →+* S) :
    IsRoot (map g q) (map g f) where
  one := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, h.one, map_one]
  square := by simpa using congrArg (PowerSeries.map g) h.square

lemma IsRoot.sparse {m : ℕ} (hm : m ≠ 0) (h : IsRoot q f)
    (sp : q ∈ (expand m hm).range) (hn : ¬m ∣ n) :
    coeff n f = 0 := by
  obtain ⟨q, rfl⟩ := sp
  change IsRoot (expand m hm q) f at h
  have hq : constantCoeff q = 1 := by simpa [constantCoeff_expand] using h.start
  have : f = expand m hm (root q) := h.unique
    { one := by rw [constantCoeff_expand, (isRoot hq).one]
      square := by rw [← map_pow, ← map_mul, (isRoot hq).square, map_one] }
  rw [this, coeff_expand_of_not_dvd _ _ _ hn]

lemma IsRoot.coeff_congr (h : IsRoot q f) (h' : IsRoot q' f')
    (dv : X ^ n ∣ q - q') {k : ℕ} (hk : k < n) :
    coeff k f = coeff k f' := by
  have hv : X ^ n ∣ f - f' := by
    rw [h.dvd_sub_iff h'.one, ← h'.square, ← sub_mul]
    exact dvd_mul_of_dvd_left dv _
  simpa [sub_eq_zero] using X_pow_dvd_iff.mp hv k hk

private lemma variation {A : Type*} [CommRing A] {x y q h : A}
    (h0 : q * x^2 = 1) (h1 : (q+h) * y^2 = 1)
    (nil : h^2 = 0) (u : IsUnit (q * (x+y))) (j : ℕ) :
    2 * (y^j - x^j) + j * h * x^(j+2) = 0 := by
  have base : q * (x+y) * (y-x) + h * y^2 = 0 := by
    linear_combination h1 - h0
  have sep : h * (y-x) = 0 := by
    apply u.mul_right_eq_zero.mp
    linear_combination h * base - y^2 * nil
  have one : 2 * (y-x) + h * x^3 = 0 := by
    apply u.mul_right_eq_zero.mp
    linear_combination 2 * base + h*x*(x+y) * h0 - (x + 2*y) * sep
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    linear_combination y * ih + x^j * one - (j:A)*x^(j+2)*sep

private lemma variation_mod {A : Type*} [CommRing A] {x y q h d : A}
    (h0 : q * x^2 = 1) (h1 : (q+h) * y^2 = 1)
    (nil : d ∣ h^2) (u : IsUnit (q * (x+y))) (j : ℕ) :
    d ∣ 2 * (y^j - x^j) + j * h * x^(j+2) := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at nil ⊢
  let f := Ideal.Quotient.mk (Ideal.span ({d} : Set A))
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, map_natCast]
  apply variation (q := f q)
  · simpa [f] using congrArg f h0
  · simpa [f] using congrArg f h1
  · simpa using nil
  · simpa [f] using u.map f

/-- First order variation, modulo `X^(2n)`. Allows additional multiplier `p`. -/
theorem IsRoot.variation_coeff (hq : IsRoot q f) (hq' : IsRoot q' f')
    {h : R⟦X⟧} (diff : q' = q + X^n * h) (p : R⟦X⟧) (j : ℕ)
    {k : ℕ} (hk : k < n) :
    2 * (coeff (k+n) (f'^j * p) - coeff (k+n) (f^j * p)) +
      j * coeff k (f^(j+2) * (p * h)) = 0 := by
  have dv : X^(n+n) ∣ 2 * (f'^j - f^j) + (j:R⟦X⟧) * (X^n * h) * f^(j+2) := by
    apply variation_mod hq.square (by rw [← diff]; exact hq'.square)
    · rw [mul_pow, pow_add, sq]
      exact dvd_mul_right _ _
    · rw [isUnit_iff_constantCoeff, map_mul, map_add, hq.one, hq'.one, hq.start, one_mul]
      exact_mod_cast (isUnit_iff_ne_zero.mpr (by norm_num : (1+1:ℚ) ≠ 0)).map (algebraMap ℚ R)
  have hv : X^(n+n) ∣
      (2:ℕ) • (f'^j * p - f^j * p) + j • (X^n * (f^(j+2) * (p * h))) := by
    convert dvd_mul_of_dvd_left dv p using 1
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have := X_pow_dvd_iff.mp hv (k+n) (by omega)
  rw [map_add, map_nsmul, map_nsmul, map_sub, coeff_X_pow_mul] at this
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using this

lemma IsRoot.variation_low (hq : IsRoot q f) (hq' : IsRoot q' f')
    {h : R⟦X⟧} (diff : q' = q + X^n * h) (hn : 0 < n) :
    2 * (coeff n f' - coeff n f) + constantCoeff h = 0 := by
  simpa [coeff_zero_eq_constantCoeff, hq.one] using hq.variation_coeff hq' diff 1 1 hn

/-! ## Maximizing prefixes

The following maximization trick is a convenient alternative to
explicit Kronecker substitution to avoid collisions of degrees.
-/

namespace MaxJet

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

def jets (ℓ : R →+ V) (N : ℕ) (q : R⟦X⟧) : Submodule K V :=
  Submodule.span K ((fun n ↦ ℓ (coeff n (root q))) '' Set.Iio N)

theorem jets_mono {ℓ : R →+ V} {N M : ℕ} (h : N ≤ M)
    (h0 : constantCoeff q = 1) (h0' : constantCoeff q' = 1)
    (dv : X^N ∣ q' - q) : jets K ℓ N q ≤ jets K ℓ M q' := by
  apply Submodule.span_mono
  rintro _ ⟨n, hn : n < N, rfl⟩
  exact ⟨n, hn.trans_le h, congrArg ℓ ((isRoot h0').coeff_congr (isRoot h0) dv hn)⟩

variable {K} [CharZero K] {ι : Type*}

private lemma step_mem
    (ℓ : R →+ V) (S : Submodule K V)
    (hq : constantCoeff q = 1) (hq' : constantCoeff q' = 1)
    {j k : ℕ} {p h : R⟦X⟧} (diff : q' = q + X^n * h)
    (hk : k < n) (hj : 0 < j)
    (lo : ℓ (coeff (k+n) (root q ^ j * p)) ∈ S)
    (hi : ℓ (coeff (k+n) (root q' ^ j * p)) ∈ S) :
    ℓ (coeff k (root q ^ (j+2) * (p * h))) ∈ S := by
  have eq := (isRoot hq).variation_coeff (isRoot hq') diff p j hk
  rw [← S.smul_mem_iff (by exact_mod_cast hj.ne' : (j:K) ≠ 0),
    Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul,
    eq_neg_of_add_eq_zero_right eq, two_mul, map_neg, map_add, map_sub]
  exact S.neg_mem (S.add_mem (S.sub_mem hi lo) (S.sub_mem hi lo))

private lemma step_induction
    (ℓ : R →+ V) (S : Submodule K V)
    (Q : ι → R⟦X⟧) (directions : Set R)
    (hq : ∀ i, constantCoeff (Q i) = 1)
    (step : ∀ i k, ∀ h ∈ directions, ∃ i', ∃ n > k, Q i' = Q i + X^n * C h)
    (base : ∀ i n, ℓ (coeff n (root (Q i))) ∈ S)
    (i : ι) (ps : List R) (hps : ∀ p ∈ ps, p ∈ directions) :
    ℓ ps.prod ∈ S := by
  suffices ∀ k, ℓ (coeff k (root (Q i) ^ (2*ps.length+1) * C ps.prod)) ∈ S by
    simpa [coeff_zero_eq_constantCoeff, (isRoot (hq i)).one] using this 0
  induction ps generalizing i with
  | nil =>
      intro k
      simpa using base i k
  | cons p ps ih =>
      intro k
      rw [List.forall_mem_cons] at hps
      rw [List.prod_cons, mul_comm p, map_mul C, List.length_cons,
        show 2*(ps.length+1)+1 = 2*ps.length+1+2 by omega]
      obtain ⟨i', n, hn, e⟩ := step i k p hps.1
      exact step_mem ℓ S (hq i) (hq i') e hn (by omega)
        (ih i hps.2 _) (ih i' hps.2 _)

variable (K) [Module.Finite K V]

/-- Suppose `Q` is a family of formal series normalized at 0; contains the
constant series 1; and every series in it can be varied by any positive
monomial times any element from `directions`. Fix an additive map `ℓ` to
a finite dimensional vector space. Then some family member has a finite jet
of its inverse root which already captures the `ℓ`-image of every product
of directions in its span. Moreover that jet can be arranged sparse to
arbitrary modulus. Both conclusions hold for every series agreeing on that
jet, whether or not it's in the family. -/
theorem exists_jet
    (ℓ : R →+ V) (Q : ι → R⟦X⟧) (directions : Set R)
    (hq : ∀ i, constantCoeff (Q i) = 1)
    (start : ∃ i, Q i = 1)
    (vary : ∀ i, ∀ h ∈ directions, ∀ n : ℕ, 0 < n →
      ∃ i', Q i' = Q i + X^n * C h)
    (m : ℕ) (hm : m ≠ 0) :
    ∃ i, ∃ N > 0, ∀ q : R⟦X⟧, constantCoeff q = 1 → X^N ∣ q - Q i →
      (∀ k < N, ¬m ∣ k → coeff k (root q) = 0) ∧
      (∀ ps : List R, (∀ p ∈ ps, p ∈ directions) →
        ℓ ps.prod ∈ jets K ℓ N q) := by
  let E := (expand (R := R) m hm).range
  let A := {S : Submodule K V | ∃ i, ∃ N > 0, Q i ∈ E ∧ jets K ℓ N (Q i) = S}
  have nonem : A.Nonempty := by
    obtain ⟨i, h⟩ := start
    exact ⟨_, i, 1, Nat.zero_lt_succ _, h.symm ▸ one_mem E, rfl⟩
  obtain ⟨_, ⟨i, N, hn, he, rfl⟩, hmax⟩ :=
    WellFoundedGT.exists_maximal inferInstance A nonem
  refine ⟨i, N, hn, fun q hq0 hv => ⟨fun k hk hmk => ?_, fun ps hps => ?_⟩⟩
  · rw [(isRoot hq0).coeff_congr (isRoot (hq i)) hv hk]
    exact (isRoot (hq i)).sparse hm he hmk
  apply jets_mono K le_rfl (hq i) hq0 hv
  let κ := { j : ι // Q j ∈ E ∧ X^N ∣ Q j - Q i }
  let i₀ : κ := ⟨i, he, by simp⟩
  refine step_induction ℓ _ (fun j : κ => Q j.val) directions
      (fun j => hq j.val) ?_ ?_ i₀ ps hps
  · rintro ⟨j, hj, hd⟩ k p hp
    let n := m * (k+N)
    have hn' : k+N ≤ n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
    obtain ⟨j', e⟩ := vary j p hp n (by omega)
    refine ⟨⟨j', ?_, ?_⟩, n, by omega, e⟩
    · rw [e]
      apply add_mem hj
      refine ⟨X^(k+N) * C p, ?_⟩
      change expand m hm (X^(k+N) * C p) = _
      rw [map_mul, map_pow, expand_X, expand_C, ← pow_mul]
    · rw [e, add_sub_right_comm]
      exact dvd_add hd (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  · rintro ⟨j, hj, hd⟩ n
    apply hmax (show jets K ℓ (N+n) (Q j) ∈ A from
      ⟨j, N+n, by omega, hj, rfl⟩) (jets_mono K (by omega) (hq i) (hq j) hd)
    exact Submodule.subset_span ⟨n, show n < N+n by omega, rfl⟩

end MaxJet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Pollen
