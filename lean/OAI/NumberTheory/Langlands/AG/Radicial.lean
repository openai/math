module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
import OAI.NumberTheory.Langlands.AG.PointEq
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Integral radicial maps into a perfect ring

Let R→S integral with S reduced in characteristic p, R perfect.
Suppose field-theoretically radicial, that is, any two maps S→L to a field
agreeing on R are equal. Then R→S is surjective.

Reduce to a finite extension by lying-over. We argue using linear forms.
For each x in S, some Frobenius power y has matching
tensor left/right images by nilpotence. Thus all linear forms to a given residue field
taking one to one agree on y, by applying them in the two tensor factors. At a minimal
prime of the conductor, this forces y to come from the base locally: if not, one can
choose its value in such a linear form freely. Thus x too comes from the base locally,
by perfection. By finite generation, this contradicts the conductor.
-/

public section

namespace OAI.NumberTheory.Langlands.AG
open Function TensorProduct

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

namespace RadicialAux

private lemma wipe {I P : Ideal R} (hi : I.IsRadical) (hp : P ∈ I.minimalPrimes)
    {x} (hx : x ∈ P) : ∃ s ∉ P, s * x ∈ I := by
  let := hp.1.1
  let U := P.primeCompl ⊔ Submonoid.powers x
  have meet : ¬Disjoint (I : Set R) (U : Set R) := by
    intro h
    obtain ⟨Q, hq, hIQ, hdis⟩ := I.exists_le_prime_disjoint U h
    have hqp : Q ≤ P := fun y hy => by
      by_contra he
      exact Set.disjoint_left.mp hdis hy ((show P.primeCompl ≤ U from le_sup_left) he)
    exact Set.disjoint_left.mp hdis (hp.2 ⟨hq, hIQ⟩ hqp hx)
      ((show Submonoid.powers x ≤ U from le_sup_right) ⟨1, pow_one _⟩)
  obtain ⟨_, hy, hyu⟩ := Set.not_disjoint_iff.mp meet
  obtain ⟨s, hs, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hyu
  refine ⟨s, hs, hi ⟨n+1, ?_⟩⟩
  rw [show (s*x)^(n+1) = (s^n*x)*(s*x^n) by ring]
  exact I.mul_mem_left _ hy

private abbrev scal (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  LinearMap.range (Algebra.linearMap R S)

private abbrev cond (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :=
  (scal R S).colon Set.univ

variable {K : Type} [Field K] [Algebra R K]

private def Single (N : Submodule R (S × K)) :=
  ∀ v : K, ((0:S), v) ∈ N → v = 0

private lemma add_point {N : Submodule R (S × K)} {x : S} {y : K}
    (h : ∀ (r : R) (v : K), (r • x, v) ∈ N → v = r • y) :
    ∃ N' : Submodule R (S × K), N ≤ N' ∧ Single N' ∧ (x, y) ∈ N' := by
  refine ⟨N ⊔ Submodule.span R {(x, y)}, le_sup_left, ?_,
    Submodule.mem_sup_right (Submodule.subset_span rfl)⟩
  intro w hw
  obtain ⟨⟨z, v⟩, hz, b, hb, E⟩ := Submodule.mem_sup.mp hw
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
  have h₁ : z = -r • x := by simpa [← eq_neg_iff_add_eq_zero] using congrArg Prod.fst E
  have h₂ : v + r • y = w := congrArg Prod.snd E
  subst z
  rw [← h₂, h _ _ hz, neg_smul, neg_add_cancel]

private lemma Single.unique {N : Submodule R (S × K)} (hn : Single N)
    {x z : S} {y w : K} (h : (x, y) ∈ N) (h' : (z, w) ∈ N) (e : x = z) :
    y = w := by
  subst z
  exact sub_eq_zero.mp (hn _ (by simpa using N.sub_mem h h'))

private lemma extend
    (hw : ∀ (r : R), algebraMap R K r = 0 → ∀ x : S, ∃ s, algebraMap R K s ≠ 0 ∧
      ∃ t : R, s • r • x = t • (1:S) ∧ algebraMap R K t = 0)
    {N : Submodule R (S × K)} (hn : Single N) (h1 : ((1:S), (1:K)) ∈ N)
    (x : S) :
    ∃ y, ∃ N' : Submodule R (S × K), N ≤ N' ∧ Single N' ∧ (x, y) ∈ N' := by
  by_cases e : ∃ (a : R), algebraMap R K a ≠ 0 ∧ ∃ v : K, (a • x, v) ∈ N
  · obtain ⟨a, ha, v, hv⟩ := e
    refine ⟨v / algebraMap R K a, add_point ?_⟩
    intro r w hw'
    have h : a • w = r • v :=
      hn.unique (N.smul_mem a hw') (N.smul_mem r hv) (smul_comm ..)
    rw [Algebra.smul_def, Algebra.smul_def] at h
    rw [Algebra.smul_def, ← mul_div_assoc, ← h, mul_div_cancel_left₀ _ ha]
  · refine ⟨0, add_point ?_⟩
    intro r w hw'
    obtain ⟨s, hs, t, he, ht⟩ := hw r (by_contra fun h => e ⟨r, h, w, hw'⟩) x
    have h : s • w = t • (1:K) :=
      hn.unique (N.smul_mem s hw') (N.smul_mem t h1) he
    rw [Algebra.smul_def, Algebra.smul_def, ht, zero_mul] at h
    rw [smul_zero]
    exact (mul_eq_zero.mp h).resolve_left hs

private lemma linearize
    (hw : ∀ (r : R), algebraMap R K r = 0 → ∀ x : S, ∃ s, algebraMap R K s ≠ 0 ∧
      ∃ t : R, s • r • x = t • (1:S) ∧ algebraMap R K t = 0)
    {N : Submodule R (S × K)} (hn : Single N) (h1 : ((1:S), (1:K)) ∈ N) :
    ∃ f : S →ₗ[R] K, ∀ x v, (x, v) ∈ N → f x = v := by
  obtain ⟨M, le, hmax⟩ := zorn_le_nonempty₀ {M | Single M} (by
    intro c sub hc y hy
    refine ⟨sSup c, ?_, fun _ hz => le_sSup hz⟩
    intro v hv
    obtain ⟨m, hm, h⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp hv
    exact sub hm v h) N hn
  have hm : Single M := hmax.1
  have full (x : S) : ∃ v, (x, v) ∈ M := by
    obtain ⟨v, M', hle, hm', h⟩ := extend hw hm (le h1) x
    exact ⟨v, hmax.2 hm' hle h⟩
  choose f hf using full
  exact ⟨⟨⟨f, fun _ _ => hm.unique (hf _) (M.add_mem (hf _) (hf _)) rfl⟩,
    fun _ _ => hm.unique (hf _) (M.smul_mem _ (hf _)) rfl⟩,
    fun _ _ h => hm.unique (hf _) (le h) rfl⟩

private lemma scalarize
    (hi : ∀ r t, algebraMap R S r = algebraMap R S t → algebraMap R K r = algebraMap R K t)
    (hw : ∀ (r : R), algebraMap R K r = 0 → ∀ x : S, ∃ s, algebraMap R K s ≠ 0 ∧
      ∃ t : R, s • r • x = t • (1:S) ∧ algebraMap R K t = 0)
    {x : S} (h : x ⊗ₜ[R] (1:S) = 1 ⊗ₜ[R] x) :
    ∃ r : R, algebraMap R K r ≠ 0 ∧ r • x ∈ scal R S := by
  by_contra! hh
  have any (y : K) : ∃ f : S →ₗ[R] K, f 1 = 1 ∧ f x = y := by
    let z : S × K := (1, 1)
    obtain ⟨N, le, hn, h⟩ := add_point (N := Submodule.span R {z}) (x := x) (y := y) (by
      intro r v he
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he
      have h₁ : algebraMap R S a = r • x := by
        simpa [z, Algebra.smul_def] using congrArg Prod.fst ha
      have h₂ : algebraMap R K a = v := by
        simpa [z, Algebra.smul_def] using congrArg Prod.snd ha
      have hr : algebraMap R K r = 0 := by_contra fun h => hh r h ⟨a, h₁⟩
      obtain ⟨s, hs, t, e, ht⟩ := hw r hr x
      rw [← h₁, Algebra.smul_def, Algebra.smul_def, ← map_mul, mul_one] at e
      rw [← hi _ _ e, map_mul, h₂] at ht
      rw [Algebra.smul_def, hr, zero_mul]
      exact (mul_eq_zero.mp ht).resolve_left hs)
    have h1 := le (Submodule.subset_span (Set.mem_singleton z))
    obtain ⟨f, hf⟩ := linearize hw hn h1
    exact ⟨f, hf _ _ h1, hf _ _ h⟩
  obtain ⟨f, hf, hf'⟩ := any 0
  obtain ⟨g, hg, hg'⟩ := any 1
  have := congrArg (fun t => TensorProduct.lift (LinearMap.mul R K) (TensorProduct.map f g t)) h
  simp [hf, hf', hg, hg'] at this

variable (p : ℕ) [Fact p.Prime] [ZeroCast R p]

private lemma coinvariant
    (hrad : ∀ (K : Type) [Field K] [Algebra R K] (f g : S →ₐ[R] K), f = g)
    (x : S) : ∃ n : ℕ, let y := x^(p^n); y ⊗ₜ[R] (1:S) = 1 ⊗ₜ[R] y := by
  let A := S ⊗[R] S
  let l : S →ₐ[R] A := Algebra.TensorProduct.includeLeft
  let r : S →ₐ[R] A := Algebra.TensorProduct.includeRight
  have h : l x - r x ∈ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨-, hq⟩
    let π := IsScalarTower.toAlgHom R A Q.ResidueField
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun (hrad _ (π.comp l) (π.comp r)) x
  obtain ⟨n, hn⟩ := h
  use n
  change l _ = r _
  rw [map_pow, map_pow]
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim ..
  have := ZeroCast.algebra R A p
  have := ZeroCast.charP A p
  rw [← sub_eq_zero, ← sub_pow_char_pow]
  exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hn

variable [IsReduced S] [PerfectRing R p]

private lemma scal_root {x : S} (n : ℕ) (hx : x^(p^n) ∈ scal R S) : x ∈ scal R S := by
  cases subsingleton_or_nontrivial S
  · exact ⟨0, Subsingleton.elim ..⟩
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  have := ZeroCast.charP R p
  have := ZeroCast.algebra R S p
  have := ZeroCast.charP S p
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, rfl⟩ := (iterateFrobeniusEquiv R p n).surjective a
  refine ⟨b, ?_⟩
  change algebraMap R S _ = _ at ha ⊢
  rw [← sub_eq_zero, ← isNilpotent_iff_eq_zero]
  refine ⟨p^n, ?_⟩
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at ha
  simpa only [sub_pow_char_pow, ← map_pow, sub_eq_zero] using ha

include p in
private lemma rad : (cond R S).IsRadical := by
  rintro a ⟨n, hn⟩
  refine Submodule.mem_colon.mpr fun x _ => scal_root p n ?_
  rw [Algebra.smul_def, mul_pow, ← map_pow]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (Nat.lt_pow_self (n := n) (Fact.out : p.Prime).one_lt).le
  rw [hk, pow_add, map_mul, mul_assoc, ← Algebra.smul_def]
  exact Submodule.mem_colon.mp hn _ trivial

include p in
private lemma locally
    (hrad : ∀ (K : Type) [Field K] [Algebra R K] (f g : S →ₐ[R] K), f = g)
    {P : Ideal R} (hP : P ∈ (cond R S).minimalPrimes) (x : S) :
    ∃ r ∉ P, r • x ∈ scal R S := by
  have := hP.1.1
  obtain ⟨n, hn⟩ := coinvariant p hrad x
  have hw : ∀ r, algebraMap R P.ResidueField r = 0 → ∀ x : S,
      ∃ s, algebraMap R P.ResidueField s ≠ 0 ∧ ∃ t : R, s • r • x = t • (1:S) ∧
        algebraMap R P.ResidueField t = 0 := by
    simp only [Ne, Ideal.algebraMap_residueField_eq_zero]
    intro r hr x
    obtain ⟨s, hs, hc⟩ := wipe (rad p) hP hr
    obtain ⟨t, ht⟩ := Submodule.mem_colon.mp hc x trivial
    change algebraMap R S t = _ at ht
    refine ⟨s, hs, t, by rw [Algebra.smul_def t, mul_one, ht, mul_smul], hP.1.2 ?_⟩
    refine Submodule.mem_colon.mpr fun y _ => ?_
    rw [Algebra.smul_def, ht, smul_mul_assoc]
    exact Submodule.mem_colon.mp hc _ trivial
  have hi (r t : R) (e : algebraMap R S r = algebraMap R S t) :
      algebraMap R P.ResidueField r = algebraMap R P.ResidueField t := by
    rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
    apply hP.1.2
    refine Submodule.mem_colon.mpr fun y _ => ?_
    rw [Algebra.smul_def, map_sub, e, sub_self, zero_mul]
    exact (scal R S).zero_mem
  obtain ⟨r, hr, h⟩ := scalarize hi hw hn
  refine ⟨r, mt Ideal.algebraMap_residueField_eq_zero.mpr hr, scal_root p n ?_⟩
  rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
  obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  rw [e, pow_succ, mul_smul, ← e]
  exact (scal R S).smul_mem _ h

end RadicialAux
open RadicialAux

/-- Over a perfect ring in positive characteristic,
there is no proper reduced finite radicial extension. -/
private lemma finite_radicial_eq (p : ℕ) [Fact p.Prime] [ZeroCast R p] [PerfectRing R p]
    [IsReduced S] [Module.Finite R S]
    (hrad : ∀ (K : Type) [Field K] [Algebra R K] (f g : S →ₐ[R] K), f = g) :
    Surjective (algebraMap R S) := by
  classical
  suffices cond R S = ⊤ by
    intro x
    have := Submodule.mem_colon.mp (show (1:R) ∈ cond R S from this.symm ▸ trivial) x trivial
    rw [one_smul] at this
    exact this
  by_contra h
  obtain ⟨P, hP⟩ := (cond R S).nonempty_minimalPrimes h
  have := hP.1.1
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := S)
  choose a ha ha' using (locally p hrad hP)
  let d := ∏ i ∈ s, a i
  have hd : d ∈ P.primeCompl := prod_mem fun i _ => ha i
  apply hd
  apply hP.1.2
  have le : (⊤ : Submodule R S) ≤ (scal R S).comap (LinearMap.lsmul R S d) := by
    rw [← hs, Submodule.span_le]
    intro i hi
    change d • i ∈ scal R S
    obtain ⟨x, hx⟩ := Finset.dvd_prod_of_mem a hi
    rw [show d = _ from hx, mul_comm, mul_smul]
    exact (scal R S).smul_mem x (ha' i)
  exact Submodule.mem_colon.mpr fun _ _ => le trivial

open CategoryTheory

variable [Algebra.IsIntegral R S]

private lemma extend_field {T : Subalgebra R S}
    {K : Type} [Field K] [Algebra R K] (f : T →ₐ[R] K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (i : K →ₐ[R] L) (g : S →ₐ[R] L),
      ∀ x : T, i (f x) = g x := by
  let v := CommAlgCat.ofHom T.val
  have : Algebra.IsIntegral T S := .tower_top R
  have hv : T.val.toRingHom.IsIntegral := fun x => Algebra.IsIntegral.isIntegral (R := T) x
  obtain ⟨p, hp⟩ := hv.comap_surjective Subtype.val_injective
    (primeMap (CommAlgCat.ofHom f) ⊥)
  obtain ⟨D, α, β, r, e, -⟩ := amalgamate_prime v (CommAlgCat.ofHom f) p ⊥ hp
  let ρ := toResidue r
  refine ⟨residueAlg r, inferInstance, inferInstance, (β ≫ ρ).hom, (α ≫ ρ).hom, fun x => ?_⟩
  exact congrArg (fun h => (h ≫ ρ).hom x) e.symm

private lemma radicial_sub (T : Subalgebra R S)
    (hrad : ∀ (K : Type) [Field K] [Algebra R K] (f g : S →ₐ[R] K), f = g)
    (K : Type) [Field K] [Algebra R K] (f g : T →ₐ[R] K) : f = g := by
  obtain ⟨L, _, _, i, f', hf⟩ := extend_field f
  obtain ⟨L', _, _, j, g', hg⟩ := extend_field (i.comp g)
  ext x
  apply i.injective
  apply j.injective
  change j (i (f x)) = j (i (g x))
  rw [hf]
  simpa [hrad _ g' (j.comp f')] using (hg x).symm

/-- Over a perfect ring in positive characteristic,
there is no proper reduced integral radicial extension. -/
lemma surjective_radicial (p : ℕ) [Fact p.Prime] [ZeroCast R p] [PerfectRing R p]
    [IsReduced S]
    (hrad : ∀ (K : Type) [Field K] [Algebra R K] (f g : S →ₐ[R] K), f = g) :
    Surjective (algebraMap R S) := by
  intro x
  let T := Algebra.adjoin R {x}
  have : Module.Finite R T := Algebra.finite_adjoin_simple_of_isIntegral
    (Algebra.IsIntegral.isIntegral _)
  have : IsReduced T := isReduced_of_injective T.val Subtype.val_injective
  obtain ⟨a, ha⟩ := finite_radicial_eq p (radicial_sub T hrad) ⟨x, Algebra.subset_adjoin rfl⟩
  exact ⟨a, congrArg Subtype.val ha⟩

end OAI.NumberTheory.Langlands.AG
