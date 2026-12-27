module

public import OAI.NumberTheory.BirchSwinnertonDyer.SurfaceCore
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.Tactic.NormNum.Prime


noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind

open BSDSpec.P8.VII Polynomial

@[expose] public section

open IsLocalRing

variable {k L : Type} [Field k] [Field L]

/-- Singular reduction. -/
def Sing (P : Cpt L) : Prop :=
  (derivative (quintic L)).eval P.x = 0 ∧ 2 * P.y = 0

lemma Sing.bad {P : Cpt L} (h : Sing P) :
    (2 : L) = 0 ∨ P.y = 0 ∧ (2297 : L) = 0 := by
  rcases mul_eq_zero.mp h.2 with h' | h'
  · exact .inl h'
  refine .inr ⟨h', ?_⟩
  simpa [h.1, ← P.eqn, h'] using congrArg (eval P.x) (quintic_bezout L).symm

namespace Sing

variable {P : Cpt L} (h : Sing P)

include h

lemma two (e : (2 : L) = 0) : P.x ^ 2 + P.x + 1 = 0 := by
  have a := h.1
  rw [quintic_derivative] at a
  simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one] at a
  apply sq_eq_zero_iff.mp
  linear_combination a + (-2 * P.x ^ 4 + P.x ^ 3) * e

lemma odd (e : (2 : L) ≠ 0) : P.x + 740 = 0 := by
  obtain ⟨y, e⟩ := h.bad.resolve_left e
  have a := h.1
  rw [quintic_derivative] at a
  simp only [eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one] at a
  have d := P.eqn.symm
  simp only [y, quintic, eval_add, eval_pow, eval_X, eval_one, zero_pow (by decide : 2 ≠ 0)] at d
  linear_combination
    (-639 * P.x ^ 2 + P.x + 204) * d + (-791 * P.x ^ 3 - 919 * P.x ^ 2 + 1021 * P.x + 536) * a -
      (-2 * P.x ^ 7 - 2 * P.x ^ 6 + P.x ^ 5 - P.x ^ 4 + P.x ^ 2 + P.x) * e

/-- There's at most one other singular abscissa. -/
lemma twin {Q R : Cpt L} (hq : Sing Q) (hr : Sing R) (hq' : Q.x ≠ P.x) (hr' : R.x ≠ P.x) :
    Q.x = R.x ∧ (2 : L) = 0 := by
  have e : (2 : L) = 0 := by
    by_contra hf
    exact hq' (by linear_combination hq.odd hf - h.odd hf)
  refine ⟨?_, e⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hq')
  apply mul_left_cancel₀ (sub_ne_zero.mpr hr')
  linear_combination (R.x - P.x) * hq.two e - (Q.x - P.x) * hr.two e +
    (Q.x - R.x) * h.two e

lemma ne_one : P.y ≠ 1 := by
  intro e
  have a := h.1
  have b := h.2
  have d := P.eqn
  rw [e, mul_one] at b
  rw [e, one_pow] at d
  rw [quintic_derivative] at a
  simp only [quintic, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one] at a d
  apply one_ne_zero (α := L)
  linear_combination
    (P.x ^ 3 + P.x + 1) * a - (P.x ^ 2 + 1) * d -
      (3 * P.x ^ 7 + 5 * P.x ^ 5 + 4 * P.x ^ 4 + 3 * P.x ^ 3 + 3 * P.x ^ 2 + 2 * P.x) * b

variable (p : ℕ) [Fact p.Prime] [CharP L p]

lemma at_bad : (p = 2 ∧ (2 : L) = 0) ∨ (p = 2297 ∧ (2 : L) ≠ 0) := by
  have test (n : ℕ) (hn : n.Prime) (e : (n : L) = 0) : p = n :=
    (Nat.prime_dvd_prime_iff_eq Fact.out hn).mp ((CharP.cast_eq_zero_iff L p n).mp e)
  by_cases e : (2 : L) = 0
  · exact .inl ⟨test _ (by decide) (by simpa), e⟩
  · exact .inr ⟨test _ (by norm_num) (by simpa using (h.bad.resolve_left e).2), e⟩

/-- Certificates witnessing thickness one. -/
lemma thin {S : Type} [CommRing S] (φ : S[X] →+* L) (x : φ X = P.x) :
    ∃ Y G T D : S[X], quintic S - Y ^ 2 = G ^ 2 * T + p * D ∧ φ G = 0 ∧ φ D ≠ 0 := by
  rcases h.at_bad p with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · refine ⟨X ^ 2, X ^ 2 + X + 1, X - 3, (X ^ 2 + X + 1) * (2 * X + 2) - X, ?_, ?_, ?_⟩
    · push_cast; unfold quintic; ring
    · simpa [x] using h.two e
    · have : P.x ≠ 0 := fun hx => by simpa [hx] using h.two e
      simpa [x, h.two e]
  · refine ⟨0, X + 740, X ^ 3 - 1480 * X ^ 2 + 1642801 * X - 1620897479,
      (X + 740) * 652734193 - 96604730987, ?_, ?_, ?_⟩
    · push_cast; unfold quintic; ring
    · simpa [x, map_ofNat] using h.odd e
    · have : ((96604730987 : ℕ) : L) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff L 2297]; decide
      simpa [map_ofNat, x, h.odd e] using this

lemma integral (k : Type) [Field k] [Algebra k L] : IsIntegral k P.x := by
  apply IsAlgebraic.isIntegral
  refine ⟨derivative (quintic k), ?_, ?_⟩
  · intro e
    have := congrArg (eval 0) e
    simp [quintic_derivative] at this
  · rw [← eval_map_algebraMap, ← derivative_map, quintic_map]
    exact h.1

end Sing

section

variable {S : Type} [CommRing S] [IsLocalRing S]
local notation "ρ" => residue S
local notation "red" => mapRingHom (residue S)

/-- The uniformizer hypothesis. -/
def Exact (p : ℕ) (S : Type) [CommRing S] [IsLocalRing S] : Prop :=
  (p : S) ≠ 0 ∧ maximalIdeal S = Ideal.span {(p : S)}

variable {p : ℕ} (e : Exact p S)
include e

private lemma red_eq {V : S[X]} (h : red V = 0) : (p : S[X]) ∣ V := by
  rw [← map_natCast (C : S →+* _), C_dvd_iff_dvd_coeff]
  intro n
  change V.map ρ = 0 at h
  rw [← Ideal.mem_span_singleton, ← e.2, ← residue_eq_zero_iff, ← coeff_map, h, coeff_zero]

private lemma red_dvd {r V : S[X]} (h : red r ∣ red V) :
    ∃ M N : S[X], V = r * M + p * N := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨M, rfl⟩ := Polynomial.map_surjective _ residue_surjective m
  have : red (V - r * M) = 0 := by rw [map_sub, hm, map_mul]; exact sub_self _
  obtain ⟨N, hN⟩ := red_eq e this
  exact ⟨M, N, by rw [← hN]; abel⟩

variable [Fact p.Prime]

lemma Exact.char : CharP (ResidueField S) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast ρ, residue_eq_zero_iff, e.2]
  exact Ideal.mem_span_singleton_self _

variable [IsDomain S]

private lemma cancel {r D : S[X]} (hr : red r ≠ 0) (hd : r ∣ p * D) :
    r ∣ D := by
  have := e.char
  have hp : red (p : S[X]) = 0 := by
    rw [map_natCast, ← map_natCast (C : ResidueField S →+* _), CharP.cast_eq_zero, map_zero]
  obtain ⟨q, hq⟩ := hd
  have := congrArg red hq
  rw [map_mul, hp, zero_mul, map_mul] at this
  obtain ⟨q', rfl⟩ := red_eq e ((mul_eq_zero.mp this.symm).resolve_left hr)
  have : (p : S[X]) ≠ 0 := by
    rw [← map_natCast (C : S →+* _)]
    exact C_ne_zero.mpr e.1
  exact ⟨q', mul_left_cancel₀ this (hq.trans (mul_left_comm ..))⟩

variable [Algebra (ResidueField S) L]

/-- On factoring a graph intersection over the base ring,
each singularity can show up on at most one side. -/
lemma thickness {P : Cpt L} (hs : Sing P) {U W A : S[X]}
    (w : U * W = quintic S - A ^ 2)
    (hu : aeval P.x (red U) = 0) :
    aeval P.x (red W) ≠ 0 := by
  intro hw
  have := e.char
  have := charP_of_injective_algebraMap (algebraMap (ResidueField S) L).injective p
  let φ : S[X] →+* L := (aeval P.x).toRingHom.comp red
  have φx : φ X = P.x := by simp [φ]
  have φp : φ p = 0 := by rw [map_natCast, CharP.cast_eq_zero]
  change φ U = 0 at hu
  change φ W = 0 at hw
  obtain ⟨Y, G, T, D, h, hg, hd⟩ := hs.thin p φ φx

  have φf : φ (quintic S) = P.y ^ 2 := by simp [P.eqn, quintic, φx]
  have eq (z : L) (hz : P.y ^ 2 = z ^ 2) : z = P.y := by
    rw [← sub_eq_zero, ← sq_eq_zero_iff]
    linear_combination -hz + (P.y - z) * hs.2
  have φA := eq (φ A) (by
    simpa [hu, φf, sub_eq_zero] using congrArg φ w.symm)
  have φY := eq (φ Y) (by
    simpa only [map_sub, map_add, map_mul, map_pow, hg, φp, φf,
      sq, zero_mul, add_zero, sub_eq_zero] using congrArg φ h)

  -- Mod the squared maximal ideal at the singularity the certificate
  -- gives (quintic - A²) ≡ p D, D nonvanishing there. To see this is
  -- nonzero, work mod (p², r) for a lift r of the minimal polynomial.
  obtain ⟨r, hr⟩ := Polynomial.map_surjective ρ residue_surjective
    (minpoly (ResidueField S) P.x)
  change red r = _ at hr
  have vanish (b c : S[X]) (hb : φ b = 0) (hc : φ c = 0) :
      ∃ M N, b * c = r * M + (p : S[X]) ^ 2 * N := by
    obtain ⟨s, s', h₁⟩ := red_dvd e (r := r) (V := b) (by rw [hr]; exact minpoly.dvd _ _ hb)
    obtain ⟨t, t', h₂⟩ := red_dvd e (r := r) (V := c) (by rw [hr]; exact minpoly.dvd _ _ hc)
    exact ⟨s * c + p * s' * t, s' * t', by rw [h₁, h₂]; ring⟩

  obtain ⟨u, v, eq₁⟩ := vanish U W hu hw
  obtain ⟨s, t, eq₂⟩ := vanish (A - Y) (A + Y) (by simp [φA, φY])
    (by rw [map_add, φA, φY, ← two_mul, hs.2])
  obtain ⟨a, b, eq₃⟩ := vanish G G hg hg
  have : r ∣ D - p * (v + t - b * T) := by
    apply cancel e (by rw [hr]; exact minpoly.ne_zero (hs.integral _))
    use u + s - a * T
    linear_combination eq₁ + eq₂ - T * eq₃ - w - h
  have φr : φ r = 0 := by
    change aeval P.x (red r) = 0
    rw [hr, minpoly.aeval]
  simpa only [φr, map_sub, map_mul, φp, zero_mul, sub_zero, zero_dvd_iff, hd]
    using map_dvd φ this

end

section

variable (k) [Algebra k L]

/-- Smooth and defined over a separable extension of the ground field. -/
def Clean (P : Cpt L) : Prop :=
  ¬ Sing P ∧ IsSeparable k P.x ∧ IsSeparable k P.y

variable (p : ℕ) [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
/-- In char 2 graph intersections are separable at smooth reductions;
outside char 2 it will suffice to test low-degree packets. -/
lemma clean_graph (P : Cpt L) (hs : ¬ Sing P)
    (U A : k[X]) (hx : aeval P.x U = 0) (hy : aeval P.x A = P.y)
    (hu : U ≠ 0) (hd : p = 2 ∨ U.natDegree < p) : Clean k P := by
  have hi := IsAlgebraic.isIntegral (K := k) (x := P.x) ⟨U, hu, hx⟩
  have h : IsSeparable k P.x := by
    apply (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mpr
    intro hf
    rcases hd with rfl | hd
    · have : aeval P.x (quintic k - A ^ 2) = 0 := by
        rw [map_sub, map_pow, hy, ← eval_map_algebraMap, quintic_map, P.eqn, sub_self]
      obtain ⟨q, hq⟩ := minpoly.dvd k P.x this
      have := congrArg (fun f => aeval P.x (derivative f)) hq
      have two : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
      have two' : (2 : L) = 0 := by simpa [map_ofNat] using congrArg (algebraMap k L) two
      rw [map_sub, derivative_sq, two, map_zero, zero_mul, zero_mul, sub_zero, derivative_mul,
        hf, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul, ← eval_map_algebraMap,
        ← derivative_map, quintic_map] at this
      exact hs ⟨this, by rw [two', zero_mul]⟩
    · have pos := minpoly.natDegree_pos hi
      have less := lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd k P.x hx) hu) hd
      apply less.not_ge
      apply Nat.le_of_dvd pos
      rw [← CharP.cast_eq_zero_iff k p]
      have := congrArg (fun u => u.coeff ((minpoly k P.x).natDegree - 1)) hf
      rwa [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel pos,
        (minpoly.monic hi).coeff_natDegree, one_mul, coeff_zero] at this
  refine ⟨hs, h, ?_⟩
  rw [← hy, ← mem_separableClosure_iff]
  apply (Algebra.adjoin_le (S := (separableClosure k L).toSubalgebra) _)
    (aeval_mem_adjoin_singleton k P.x)
  exact Set.singleton_subset_iff.mpr (mem_separableClosure_iff.mpr h)

include p in
/-- In particular the horizontal section y = 1 gives only clean points. -/
lemma clean_one (P : Cpt L) (hy : P.y = 1) : Clean k P := by
  let := (ZMod.castHom (dvd_refl p) k).toAlgebra
  let := ((algebraMap k L).comp (algebraMap (ZMod p) k)).toAlgebra
  have : IsScalarTower (ZMod p) k L := .of_algebraMap_eq' rfl
  refine ⟨fun h => h.ne_one hy, IsSeparable.tower_top (F := ZMod p) k ?_, ?_⟩
  · apply PerfectField.separable_of_irreducible
    apply minpoly.irreducible
    apply IsAlgebraic.isIntegral
    exact ⟨_, quintic_sub_ne 1, by
      rw [← eval_map_algebraMap, Polynomial.map_sub, quintic_map]
      simp [← P.eqn, hy]⟩
  · rw [hy, ← mem_separableClosure_iff]
    exact one_mem _

omit [Fact p.Prime] [CharP k p] in
lemma clean_minus_seed : Clean k (Cpt.seed L).flip := by
  refine ⟨by simp [Sing, quintic_derivative], ?_, ?_⟩
  · exact mem_separableClosure_iff.mp (zero_mem _)
  · exact mem_separableClosure_iff.mp (neg_mem (one_mem _))

end

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Wind
