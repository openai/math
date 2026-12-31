module

public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.Principal
import OAI.NumberTheory.Langlands.Catenary
import OAI.NumberTheory.Langlands.LocalBasis
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.IsBCBasis

/-!
# Cutting down by a vector bundle section

Through any zero, the zero locus cuts each local irreducible piece in codimension
at most the rank (more precisely we give the interval-of-specializations version).
After passage to a chart, we prove this directly for schemes locally of finite
expansion; in particular this works on perfections of finite type schemes.

For the principal ideal step, we reduce to the Noetherian case: under an integral
projection to an affine of finite type, minimality of the prime containing one
equation can be descended through a finite intermediate algebra. The argument
expresses this minimality as radical membership of *finitely many* generators
downstairs after localization, and remembers witnesses of membership.
-/

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {R : Type} [CommRing R]

namespace SectionCut

open Langlands


lemma witness {q : Ideal R} [q.IsPrime] {p : Ideal R} {a b : R}
    (h : q ∈ (Ideal.span {a} ⊔ p).minimalPrimes) (hb : b ∈ q) :
    ∃ t u, t ∉ q ∧ ∃ n : ℕ, t * b ^ n - u * a ∈ p := by
  let A := Localization.AtPrime q
  have hq := Ideal.mem_map_of_mem (algebraMap R A) hb
  rw [← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes A q _ h] at hq
  obtain ⟨n, hn⟩ := hq
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl] at hn
  obtain ⟨t, ht, e⟩ := hn
  obtain ⟨u, c, hc, eq⟩ := Ideal.mem_span_singleton_sup.mp e
  exact ⟨t, u, ht, n, by rwa [← eq, add_sub_cancel_left]⟩

lemma covBy (A : Type) [CommRing A] [IsNoetherianRing A] [Algebra A R]
    [hi : Algebra.IsIntegral A R] {p q : PrimeSpectrum R} {a : R}
    (hp : a ∉ p.asIdeal)
    (h : q.asIdeal ∈ (Ideal.span {a} ⊔ p.asIdeal).minimalPrimes) :
    p ⋖ q := by
  have hpq : p ≤ q := le_sup_right.trans h.le
  have hq := (q.asIdeal.span_singleton_le_iff_mem).mp (le_sup_left.trans h.le)
  let J := q.asIdeal.comap (algebraMap A R)
  obtain ⟨s, hs, he⟩ := Submodule.fg_def.mp (isNoetherian_def.mp inferInstance J)
  change Ideal.span s = J at he
  choose t u ht n e using fun b : s => witness h
    (b := algebraMap A R b) (show b.val ∈ J by rw [← he]; exact Ideal.subset_span b.property)

  -- Noetherian subalgebra containing witnesses for generators of J.
  have := hs.to_subtype
  let B := Algebra.adjoin A (insert a (Set.range t ∪ Set.range u))
  let a' : B := ⟨a, Algebra.subset_adjoin (Set.mem_insert ..)⟩
  let f := algebraMap A B
  let g := algebraMap B R
  have hf : f.IsIntegral :=
    (Algebra.IsIntegral.of_injective B.val Subtype.val_injective).1
  have hg : g.IsIntegral := .tower_top f g hi.1
  have : Algebra.FiniteType A B := .adjoin_of_finite
    (((Set.finite_range t).union (Set.finite_range u)).insert a)
  have := Algebra.FiniteType.isNoetherianRing A B
  obtain ⟨z, hz, hzq, haz⟩ := principal_cut
    (hg.strictMono_comap.monotone hpq) (a := a') hp hq
  have hz' : PrimeSpectrum.comap g q = z := by
    refine (hzq.eq_of_not_lt fun h' => (hf.strictMono_comap h').not_ge ?_).symm
    change J ≤ z.asIdeal.comap f
    rw [← he, Ideal.span_le]
    intro x hx
    let b : s := ⟨x, hx⟩
    let t' : B := ⟨t b, Algebra.subset_adjoin (.inr (.inl ⟨b, rfl⟩))⟩
    let u' : B := ⟨u b, Algebra.subset_adjoin (.inr (.inr ⟨b, rfl⟩))⟩
    have key : t' * f x ^ n b - u' * a' ∈ z.asIdeal := hz.lt.le (e b)
    have hh := z.asIdeal.add_mem key (z.asIdeal.mul_mem_left u' haz)
    rw [sub_add_cancel] at hh
    exact z.isPrime.mem_of_pow_mem _
      ((z.isPrime.mem_or_mem hh).resolve_left (fun ht' => ht b (hzq ht')))
  rw [← hz'] at hz
  exact ⟨lt_of_le_not_ge hpq (fun h' => hp (h' hq)),
    fun _ h₁ h₂ => hz.2 (hg.strictMono_comap h₁) (hg.strictMono_comap h₂)⟩

variable [Algebra k R]

open Order (coheight)

lemma one (hf : Algebra.FiniteExpansion k R) {p q : PrimeSpectrum R} (h : p ≤ q)
    {a : R} (hq : a ∈ q.asIdeal) :
    ∃ z, p ≤ z ∧ z ≤ q ∧ a ∈ z.asIdeal ∧ coheight p ≤ coheight z + 1 := by
  by_cases hp : a ∈ p.asIdeal
  · exact ⟨p, le_rfl, h, hp, le_self_add⟩
  obtain ⟨P, hP, hPq⟩ := Ideal.exists_minimalPrimes_le
    (sup_le ((q.asIdeal.span_singleton_le_iff_mem).mpr hq) h)
  refine ⟨⟨P, hP.isPrime⟩, le_sup_right.trans hP.le, hPq,
    (P.span_singleton_le_iff_mem).mp (le_sup_left.trans hP.le),
    (hf.coheight_of_covBy ?_).le⟩
  obtain ⟨s, hs, hi⟩ := hf
  let A := Algebra.adjoin k s
  have : Algebra.FiniteType k A := .adjoin_of_finite hs
  have := Algebra.FiniteType.isNoetherianRing k A
  have : Algebra.IsIntegral A R := ⟨hi⟩
  exact covBy A hp hP

lemma many (hf : Algebra.FiniteExpansion k R) {p q : PrimeSpectrum R} (h : p ≤ q)
    {n : ℕ} (a : Fin n → R) (hq : ∀ i, a i ∈ q.asIdeal) :
    ∃ z, p ≤ z ∧ z ≤ q ∧ (∀ i, a i ∈ z.asIdeal) ∧ coheight p ≤ coheight z + n := by
  induction n with
  | zero => exact ⟨p, le_rfl, h, fun i => i.elim0, le_self_add⟩
  | succ n ih =>
    obtain ⟨r, hr, hr', hrr, hd⟩ := ih (a ∘ Fin.succ) (fun i => hq _)
    obtain ⟨z, hz, hz', hzz, hd'⟩ := one hf hr' (hq 0)
    refine ⟨z, hr.trans hz, hz', Fin.cases hzz (fun i => hz (hrr i)), hd.trans ?_⟩
    rw [Nat.cast_succ, add_comm _ 1, ← add_assoc]
    exact add_le_add_left hd' _

end SectionCut

variable {X : Space k} {E : QC X} {n : ℕ}

lemma SectionCut.coordinates (s : E.Sec) {A : CommAlgCat.{0} k} (v : X A)
    (b : Module.Basis (Fin n) A (E.obj v)) (p : PrimeSpectrum A) :
    point v p ∈ s.zeroSet ↔ ∀ i, b.repr (s.eval v) i ∈ p.asIdeal := by
  have h := E.isBC (x := v) (toResidue p) rfl
  rw [← point_toResidue, s.zeroSet_field, ← s.naturality _ rfl]
  change E.mapL _ _ (s.eval v) = 0 ↔ _
  rw [← (h.basis b).repr.map_eq_zero_iff, h.basis_repr, Finsupp.ext_iff]
  refine forall_congr' (fun i => ?_)
  rw [finsuppOver_apply]
  exact Ideal.algebraMap_residueField_eq_zero

lemma SectionCut.cut
    (hf : LocallyFiniteExpansion (toPt X)) (he : E.HasRank n)
    {s : E.Sec} {y x : X.Pt} (h : y ⤳ x) (u : x ∈ s.zeroSet) :
    ∃ z, z ∈ s.zeroSet ∧ y ⤳ z ∧ z ⤳ x ∧ dimCl y ≤ dimCl z + n := by
  have := hf.scheme
  obtain ⟨A, v, hv, hx, ⟨b⟩⟩ := he.exists_chart_basis x
  have ho : IsOpen (Set.range (point v)) := by
    rw [← range_ptMap_ofPoint]
    exact hv.isOpen
  obtain ⟨p, rfl⟩ := h.mem_open ho hx
  obtain ⟨q, rfl⟩ := hx
  have e {p q} : point v p ⤳ point v q ↔ p ≤ q :=
    (chart_ptEmbedding hv).isInducing.specializes_iff.trans
      (PrimeSpectrum.le_iff_specializes _ _).symm
  have ha : Algebra.FiniteExpansion k A := by
    rw [← RingHom.finiteExpansion_algebraMap]
    exact hf.toBase.charts.here v hv
  rw [SectionCut.coordinates s v b] at u
  obtain ⟨r, hr, hr', hrr, hd⟩ := SectionCut.many ha (e.mp h) _ u
  refine ⟨point v r, (SectionCut.coordinates s v b r).mpr hrr, e.mpr hr, e.mpr hr', ?_⟩
  have d := hf.toBase.chart_dimCl (Field.toIsField k) hv
  rwa [d, d]

/-- A rank-`n` bundle section can cut away at most `n` dimensions. -/
public lemma Charted.cut [ChartDimAPI k] (hx : Charted X) (he : E.HasRank n)
    {s : E.Sec} {y x : X.Pt} (h : y ⤳ x) (u : x ∈ s.zeroSet) :
    ∃ z, z ∈ s.zeroSet ∧ y ⤳ z ∧ z ⤳ x ∧ dimCl y ≤ dimCl z + n := by
  obtain ⟨U, f, hf, hs⟩ := hx.atlas
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, hy, rfl⟩ := hx.hasDimAtlas.goingDown hf.etale.smooth.flat h
  obtain ⟨z, hz, a, b, c⟩ := SectionCut.cut hf.domain.locallyFiniteExpansion (he.pull f)
    (s := s.pull f) hy (by rw [s.zeroSet_pull]; exact u)
  rw [s.zeroSet_pull] at hz
  refine ⟨ptMap f z, hz, a.map (continuous_ptMap _), b.map (continuous_ptMap _), ?_⟩
  have d := hf.charted.dimCl_etale hx hf.etale
  rwa [d, d]

end OAI.NumberTheory.Langlands.AG
