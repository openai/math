module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Comparing degrees

Suppose two degree functions d,e : R → ℚₚ are multiplicative (enough
for second factor generic translate by a scalar) and "characteristic
polynomials" Pₓ(t) = d(t−x) exist, monic of same degree. If ‖d‖ ≤ ‖e‖
on generic translates then d=e.

For h ∈ ℤ[X], d(h(x)) is the product of values h at roots of Pₓ.
This is proved inductively by using h(X)−h(t). The norm inequality
applies to h(x)+t for generic t, so compares products over roots.
Cancel roots in common and approximate test polynomials over ℚₚ;
two coprime residual polynomials satisfying the inequality are trivial.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Filter Topology

namespace BSD.Common

universe u

/-- Abstracting properties of the degree function or determinant. -/
structure DegreeLaw (R : Type u) [Ring R] (K : Type) [Field K] (n : ℕ) where
  deg : R → K
  poly : R → K[X]
  monic (x) : (poly x).Monic
  natDegree (x) : (poly x).natDegree = n
  eval (x) (t : ℤ) : (poly x).eval (t:K) = deg ((t:R) - x)
  cast (t : ℤ) : deg (t:R) = (t:K)^n
  mul (x) : ∀ᶠ t : ℤ in cofinite, ∀ y, deg (y * ((t:R)-x)) = deg y * deg ((t:R)-x)

namespace DegreeLaw

variable {R : Type u} [Ring R] {K : Type} [Field K] {n : ℕ}

def map (d : DegreeLaw R K n) {L : Type} [Field L] (i : K →+* L) : DegreeLaw R L n where
  deg x := i (d.deg x)
  poly x := (d.poly x).map i
  monic x := (d.monic x).map _
  natDegree x := ((d.monic x).natDegree_map _).trans (d.natDegree x)
  eval x t := by rw [← map_intCast i,eval_map_apply,d.eval]
  cast t := by rw [d.cast,map_pow,map_intCast]
  mul x := by
    filter_upwards [d.mul x] with t ht y
    rw [ht,map_mul]

def det {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : R →+* Module.End K V) (h : Module.finrank K V = n) : DegreeLaw R K n where
  deg x := LinearMap.det (ρ x)
  poly x := (ρ x).charpoly
  monic _ := LinearMap.charpoly_monic _
  natDegree _ := (LinearMap.charpoly_natDegree _).trans h
  eval x t := by rw [LinearMap.eval_charpoly,map_intCast,map_sub ρ,map_intCast ρ]
  cast t := by
    rw [map_intCast, ← map_intCast (algebraMap K (Module.End K V)),
        Algebra.algebraMap_eq_smul_one, LinearMap.det_smul,map_one,mul_one,h]
  mul x := Eventually.of_forall fun _ _ => by rw [map_mul,map_mul]


private lemma tends {h : ℤ[X]} (hh : h.natDegree ≠ 0) :
    Tendsto (fun t : ℤ => -h.eval t) cofinite cofinite := by
  refine neg_injective.tendsto_cofinite.comp ?_
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro b
  by_contra g
  have : h = C b :=
    eq_of_infinite_eval_eq _ _ ((Set.infinite_coe_iff.mp (not_finite_iff_infinite.mp g)).mono
      (by intro t ht; simpa using ht))
  simp [this] at hh

private lemma factor {h : ℤ[X]} (hh : h.natDegree ≠ 0) (t : ℤ) :
    ∃ q : ℤ[X], q.natDegree < h.natDegree ∧
      C (-h.eval t) + h = q * (C t - X) := by
  have ne : C (h.eval t) - h ≠ 0 := fun he =>
    hh (by rw [← sub_eq_zero.mp he,natDegree_C])
  obtain ⟨q,hq⟩ : X - C t ∣ C (h.eval t) - h := dvd_iff_isRoot.mpr (by simp)
  refine ⟨q,?_,by rw [map_neg, neg_add_eq_sub, ← neg_sub, hq]; ring⟩
  have g := (natDegree_sub_le (C (h.eval t)) h)
  rw [hq,natDegree_mul' (by rwa [← leadingCoeff_mul,leadingCoeff_ne_zero,← hq]), natDegree_X_sub_C,natDegree_C] at g
  omega

lemma deg_aeval [CharZero K] (d : DegreeLaw R K n) (x : R)
    (hs : (d.poly x).Splits) (h : ℤ[X]) :
    d.deg (aeval x h) = ((d.poly x).roots.map (fun a => aeval a h)).prod := by
  induction k : h.natDegree using Nat.strong_induction_on generalizing h with
  | h k' ih =>
    by_cases low : h.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero low]
      simp [d.cast,← hs.natDegree_eq_card_roots,d.natDegree]
    let Q := ((d.poly x).roots.map (fun a => X + C (aeval a h))).prod
    have E (u : K) : Q.eval u =
        ((d.poly x).roots.map (fun a => u + aeval a h)).prod := by
      simp [Q, eval_multiset_prod]
    suffices hp : d.poly (-(aeval x h)) = Q by
      simpa [hp,E] using (d.eval (-(aeval x h)) 0).symm
    apply eq_of_infinite_eval_eq
    rw [Set.infinite_iff_frequently_cofinite]
    refine Frequently.filter_mono ?_
      (Int.cast_injective.tendsto_cofinite.comp (tends low))
    apply Eventually.frequently
    rw [eventually_map]
    filter_upwards [d.mul x] with t ht
    obtain ⟨q,lt,hq⟩ := factor low t
    let s := -h.eval t
    change Polynomial.eval (s:K) _ = Q.eval (s:K)
    have lhs := congrArg (aeval x) hq
    have rhs (a : K) := congrArg (aeval a) hq
    simp only [map_add,map_mul,map_sub,aeval_X,aeval_C,algebraMap_int_eq,
      Int.coe_castRingHom] at lhs rhs
    rw [d.eval, sub_neg_eq_add, lhs, ht, ih _ (lt.trans_eq k) _ rfl, ← d.eval,
      hs.eval_eq_prod_roots, (d.monic x).leadingCoeff, one_mul, E, ← Multiset.prod_map_mul]
    simp_rw [s, rhs]

section Comparison

variable {L : Type} [NormedField L]

private def weight (s : Multiset L) (f : L → L) : ℝ := ‖(s.map f).prod‖

private lemma weight_cont (s : Multiset L) : Continuous (weight s) := by
  induction s using Multiset.induction with
  | empty => unfold weight; simp; exact continuous_const
  | cons a s ih =>
    have : weight (a ::ₘ s) = fun f => ‖f a‖ * weight s f := by ext; simp [weight]
    rw [this]
    exact (continuous_apply _).norm.mul ih

private lemma weight_add (s t : Multiset L) (f : L → L) :
    weight (s+t) f = weight s f * weight t f := by simp [weight]

private lemma weight_scale (s : Multiset L) (f : L → L) (x : L) :
    weight s (fun a => x * f a) = ‖x‖ ^ s.card * weight s f := by
  rw [weight, Multiset.prod_map_mul]
  simp [weight]

variable [CharZero L]

private lemma weight_pos (s : Multiset L) (f : L → L) :
    ∀ᶠ t : ℤ in cofinite, 0 < weight s (fun a => t + f a) := by
  induction s using Multiset.induction with
  | empty => simp [weight]
  | cons a s ih =>
    filter_upwards [ih, Int.cast_injective.tendsto_cofinite.eventually
      (eventually_cofinite_ne (-f a))] with t ht he
    have : (t:L) + f a ≠ 0 := mt eq_neg_of_add_eq_zero_left he
    simpa [weight] using mul_pos (norm_pos_iff.mpr this) ht


variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]

omit [CharZero L] in
private lemma weight_of_shift {s t : Multiset L} {f : L → L}
    (h : ∀ᶠ m : ℤ in cofinite,
      weight s (fun a => m + f a) ≤ weight t (fun a => m + f a))
    (q : ℕ) (hq : 1 < q) (hn : ‖(q:L)‖ < 1) :
    weight s f ≤ weight t f := by
  let g (n : ℕ) (a : L) := (((q:ℤ)^n:ℤ):L) + f a
  have hg : Tendsto g atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro a
    simpa [g] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).add_const (f a)
  have pow : Tendsto (fun n : ℕ => (q:ℤ)^n) atTop cofinite :=
    (pow_right_strictMono₀ (by exact_mod_cast hq : (1:ℤ) < q)).injective.tendsto_cofinite.mono_left
      atTop_le_cofinite
  exact le_of_tendsto_of_tendsto (((weight_cont s).tendsto f).comp hg)
    (((weight_cont t).tendsto f).comp hg) (pow.eventually h)


private lemma weight_extend {s t : Multiset L} (hc : s.card = t.card)
    (h : ∀ u : ℤ[X], weight s (fun a => aeval a u) ≤ weight t (fun a => aeval a u))
    (v : Polynomial ℚ_[p]) :
    weight s (fun a => aeval a v) ≤ weight t (fun a => aeval a v) := by
  let S : Set (L → L) := {f | ∃ (m : ℤ) (_ : m ≠ 0) (u : ℤ[X]), ∀ a, (m:L) * f a = aeval a u}
  have hs : S ⊆ {f | weight s f ≤ weight t f} := by
    rintro f ⟨m, hm, u, hu⟩
    specialize h u
    simp_rw [← hu] at h
    rw [weight_scale, weight_scale, hc] at h
    exact (le_of_mul_le_mul_left h (pow_pos (norm_pos_iff.mpr (by exact_mod_cast hm)) _))
  refine closure_minimal hs (isClosed_le (weight_cont s) (weight_cont t)) ?_
  induction v using Polynomial.induction_on' with
  | add u v hu hv =>
    simp only [map_add]
    refine map_mem_closure₂ (f := (·+·)) continuous_add hu hv ?_
    rintro f ⟨m,hm,i,hi⟩ g ⟨n,hn,j,hj⟩
    refine ⟨m*n, mul_ne_zero hm hn, C n * i + C m * j, fun a => ?_⟩
    simp only [Int.cast_mul,Pi.add_apply,map_add,map_mul,aeval_C,← hi,← hj,
      algebraMap_int_eq,Int.coe_castRingHom]
    ring
  | monomial n x =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
    induction x using (Padic.denseRange_ratCast p).induction_on with
    | hp =>
      exact isClosed_closure.preimage (continuous_pi fun a =>
        (continuous_algebraMap ℚ_[p] L).mul continuous_const)
    | ih r =>
      apply subset_closure
      refine ⟨r.den, by exact_mod_cast r.den_ne_zero, C r.num * X ^ n, fun a => ?_⟩
      have he := congrArg (fun x : ℚ => (x:L)) r.den_mul_eq_num
      push_cast at he
      simp [← mul_assoc, he]

private lemma aroots_eq (P Q : Polynomial ℚ_[p]) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hc : (P.aroots L).card = (Q.aroots L).card)
    (h : ∀ u : ℤ[X], ∀ᶠ m : ℤ in cofinite,
      weight (P.aroots L) (fun a => m + aeval a u) ≤
        weight (Q.aroots L) (fun a => m + aeval a u)) :
    P.aroots L = Q.aroots L := by
  let : GCDMonoid (Polynomial ℚ_[p]) := UniqueFactorizationMonoid.toGCDMonoid _
  let G := gcd P Q
  have nz : G ≠ 0 := ne_zero_of_dvd_ne_zero hp (gcd_dvd_left ..)
  let A := P / G
  let B := Q / G
  have pa : P = G * A := (EuclideanDomain.mul_div_cancel' nz (gcd_dvd_left ..)).symm
  have qb : Q = G * B := (EuclideanDomain.mul_div_cancel' nz (gcd_dvd_right ..)).symm
  obtain ⟨i,j,eq⟩ : IsCoprime A B := isCoprime_div_gcd_div_gcd hq
  rw [pa] at hp
  rw [qb] at hq
  rw [pa,qb,aroots_mul hp,aroots_mul hq] at hc h ⊢
  simp only [Multiset.card_add,Nat.add_left_cancel_iff] at hc
  have res : weight (A.aroots L) (fun a => aeval a B) ≤
      weight (B.aroots L) (fun a => aeval a B) := by
    apply weight_extend hc
    intro u
    have hn : ‖(p:L)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L),norm_algebraMap']
      exact Padic.norm_p_lt_one
    refine weight_of_shift ?_ p (Fact.out (p := p.Prime)).one_lt hn
    filter_upwards [h u, weight_pos (G.aroots L) (fun a => aeval a u)] with m hm pos
    rw [weight_add,weight_add] at hm
    exact le_of_mul_le_mul_left hm pos
  suffices hb : B.aroots L = 0 by
    simpa [hb] using hc
  by_contra hb
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero hb
  unfold weight at res
  rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨b,hb,(mem_aroots.mp hb).2⟩),
      norm_zero,norm_le_zero_iff,Multiset.prod_eq_zero_iff] at res
  obtain ⟨a,ha,he⟩ := Multiset.mem_map.mp res
  have := congrArg (aeval a) eq
  simp [(mem_aroots.mp ha).2,he] at this

variable (L) [IsAlgClosed L]

include L in
private lemma poly_eq_aux (d e : DegreeLaw R ℚ_[p] n)
    (h : ∀ y, ∀ᶠ m : ℤ in cofinite, ‖d.deg ((m:R)-y)‖ ≤ ‖e.deg ((m:R)-y)‖)
    (x : R) : d.poly x = e.poly x := by
  let i := algebraMap ℚ_[p] L
  have card (d : DegreeLaw R ℚ_[p] n) : ((d.poly x).aroots L).card = n :=
    (IsAlgClosed.splits ((d.map i).poly x)).natDegree_eq_card_roots.symm.trans
      ((d.map i).natDegree x)
  have f (d : DegreeLaw R ℚ_[p] n) (u : ℤ[X]) (m : ℤ) :
      weight ((d.poly x).aroots L) (fun a => m + aeval a u) =
        ‖d.deg ((m:R) - (-(aeval x u)))‖ := by
    have eq := (d.map i).deg_aeval x (IsAlgClosed.splits _) (C m + u)
    simp only [map_add,aeval_C,algebraMap_int_eq,Int.coe_castRingHom] at eq
    rw [sub_neg_eq_add, ← norm_algebraMap' L]
    exact congrArg norm eq.symm
  have ar : ((d.map i).poly x).roots = ((e.map i).poly x).roots :=
    aroots_eq (d.poly x) (e.poly x) (d.monic x).ne_zero (e.monic x).ne_zero
      ((card d).trans (card e).symm) (fun u => by simp only [f]; exact h _)
  apply Polynomial.map_injective i i.injective
  change (d.map i).poly x = (e.map i).poly x
  rw [(IsAlgClosed.splits ((d.map i).poly x)).eq_prod_roots,
    (IsAlgClosed.splits ((e.map i).poly x)).eq_prod_roots,
    ((d.map i).monic x).leadingCoeff, ((e.map i).monic x).leadingCoeff, ar]

/-- Comparison of characteristic polynomials. -/
theorem poly_eq (d e : DegreeLaw R ℚ_[p] n)
    (h : ∀ y, ∀ᶠ m : ℤ in cofinite, ‖d.deg ((m:R)-y)‖ ≤ ‖e.deg ((m:R)-y)‖)
    (x : R) : d.poly x = e.poly x :=
  poly_eq_aux (PadicAlgCl p) d e h x

theorem deg_eq (d e : DegreeLaw R ℚ_[p] n)
    (h : ∀ y, ∀ᶠ m : ℤ in cofinite, ‖d.deg ((m:R)-y)‖ ≤ ‖e.deg ((m:R)-y)‖)
    (x : R) : d.deg x = e.deg x := by
  have := d.eval (-x) 0
  rw [poly_eq d e h, e.eval] at this
  simpa using this.symm

end Comparison

end DegreeLaw
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
