module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion.Basic
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Contraction
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Denominators
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Filtration
import OAI.RingTheory.LogValuation.AdaptedBasis
import OAI.RingTheory.LogValuation.Gauss

/-!
# Uniform coefficient cutoffs from Cartier recurrences

For a motion with degree at most `d` on a p-basis, finitely many Taylor coefficients
suffice to test contractivity at a proposed cost. The test depends on the valuation,
the bound on loss in the Cartier expansion and the marked elements.

The proof constructs a finitely generated subalgebra of `K[X]` containing the
normalized Taylor terms `(σ.taylor j f / f) X^j` on a generating set. The maximum
weight of `X` for which the Gauss valuation is nonpositive on this algebra is piecewise
linear in the valuation. Noetherianity gives a uniform cutoff at this weight.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius

universe u

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion

open FormalMotion CartierFrame

open Set Polynomial

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {A : Subalgebra k K}

section Certificate

variable (σ : FormalMotion A) (R : Subalgebra k K[X])

/-- For each input, its polynomialized Taylor coefficients lie in a finite module. -/
private lemma fg_carrier {H : Set K}
    (h : ∀ f ∈ H, ∀ j, monomial j (σ.taylor j f / f) ∈ R)
    {f : K} (hf : f ∈ Algebra.adjoin k H) :
    ∃ V : Submodule R K[X], V.FG ∧ ∀ j, monomial j (σ.taylor j f) ∈ V := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    refine ⟨_, Submodule.fg_span_singleton (C f), fun j => Submodule.mem_span_singleton.mpr ?_⟩
    refine ⟨⟨_, h f hf j⟩, ?_⟩
    change monomial j _ * C f = _
    by_cases he : f = 0
    · simp [he]
    · rw [monomial_mul_C, div_mul_cancel₀ _ he]
  | algebraMap x =>
    refine ⟨_, Submodule.fg_span_singleton (C (algebraMap k K x)), fun j => ?_⟩
    rw [σ.taylor_algebraMap]
    split
    · subst j
      exact Submodule.mem_span_singleton_self _
    · rw [map_zero]
      exact zero_mem _
  | add _ _ _ _ ha hb =>
    obtain ⟨_, hf, ha⟩ := ha
    obtain ⟨_, hg, hb⟩ := hb
    refine ⟨_, hf.sup hg, fun j => ?_⟩
    rw [map_add, map_add]
    exact Submodule.add_mem_sup (ha j) (hb j)
  | mul _ _ _ _ ha hb =>
    obtain ⟨_, hf, ha⟩ := ha
    obtain ⟨_, hg, hb⟩ := hb
    refine ⟨_, hf.mul hg, fun j => ?_⟩
    rw [σ.taylor_mul, map_sum]
    refine sum_mem fun r hr => ?_
    rw [← Finset.mem_antidiagonal.mp hr, ← monomial_mul_monomial]
    exact Submodule.mul_mem_mul (ha _) (hb _)

/-- Noetherian cutoff. -/
private lemma exists_cutoff_of_noetherian {R M : Type*} [Ring R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    (a : ℕ → M) {V : Submodule R M} (hf : V.FG) (ha : ∀ j, a j ∈ V) :
    ∃ N : ℕ, ∀ j, ∃ b : Fin (N + 1) → R, ∑ i, b i • a i.val = a j := by
  have hg : (Submodule.span R (range a)).FG :=
    hf.of_le (Submodule.span_le.mpr (range_subset_iff.mpr ha))
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hg
  choose n hn using (fun x : s => hs x.prop)
  let N := Finset.univ.sup n
  have hsub : (s : Set M) ⊆ range (fun i : Fin (N + 1) => a i.val) := by
    intro x hx
    refine ⟨⟨_, ?_⟩, hn ⟨x, hx⟩⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ _))
  have hle := he.le.trans (Submodule.span_mono hsub)
  exact ⟨N, fun j => (Submodule.mem_span_range_iff_exists_fun R).mp
    (hle (Submodule.subset_span (mem_range_self j)))⟩

/-- Polynomial ring criterion for certification: a single finite type ring of
"effective" polynomials, containing normalized coefficients on a generating set. -/
private lemma hasCutoff_of_fg {H : Set K}
    (c : LogValuation K ValueField → ValueField)
    (gen : A ≤ Algebra.adjoin k H) (fg : R.FG)
    (h : ∀ f ∈ H, ∀ j, monomial j (σ.taylor j f / f) ∈ R)
    (hv : ∀ v : LogValuation K ValueField, v.Trivial k → ∀ P ∈ R, v.gauss (c v) P ≤ 0) :
    σ.HasCutoff {v | v.Trivial k} id c univ := by
  have := R.fg_iff_finiteType.mp fg
  have := Algebra.FiniteType.isNoetherianRing k R
  intro n f hf
  choose V fgV hV using fun i => fg_carrier σ R h (gen (hf i))
  let a (j : ℕ) (i : Fin n) := monomial j (σ.taylor j (f i))
  -- Vector of order-j terms over all inputs: these vectors live in a finite module,
  -- so their span is generated up to some cutoff N.
  obtain ⟨N, hN⟩ := exists_cutoff_of_noetherian a (Submodule.fg_pi fgV) (fun j i _ => hV i j)
  refine ⟨N, fun v ht v' _ he j hj => ?_⟩
  obtain rfl : v = v' := LogValuation.ext fun x => he (mem_univ x)
  obtain ⟨b, hb⟩ := hN j
  -- Project the relation to homogeneous degree j.
  refine ⟨fun i => (b i).val.coeff (j - i.val), fun i => ?_, fun i => ?_⟩
  · have hle := (v.le_gauss (c v) _ (j - i.val)).trans (hv v ht _ (b i).prop)
    rw [show j • c v = (j - i.val) • c v + i.val • c v from
      by rw [← add_smul, Nat.sub_add_cancel (by omega)], WithBot.coe_add, ← add_assoc]
    exact add_le_of_nonpos_left hle
  · have hp := congrFun hb i
    rw [Finset.sum_apply] at hp
    change ∑ r, (b r).val * monomial r.val (σ.taylor r.val (f i)) = monomial j (σ.taylor j (f i)) at hp
    rw [← coeff_monomial_same j (σ.taylor j (f i)), ← hp, finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa only [Nat.sub_add_cancel (show r.val ≤ j by omega)] using
      coeff_mul_monomial (b r).val r.val (j - r.val) (σ.taylor r.val (f i))

end Certificate

section CostAdjustment

/-- Price of a ring generated by positive-degree monomials. -/
private lemma exists_price (k : Type*) [Field k] [Algebra k K]
    {s : Set (ℕ × K)} (hs : s.Finite)
    (hne : s.Nonempty) (pos : ∀ i ∈ s, 0 < i.1 ∧ i.2 ≠ 0) :
    ∃ c : LogValuation K ValueField → ValueField, PiecewiseLinear univ (valuationFunctions K) c ∧
      (∀ (v : LogValuation K ValueField) (r : ValueField), (∀ i ∈ s, v i.2 + ↑(i.1 • r) ≤ 0) → r ≤ c v) ∧
      ∀ v : LogValuation K ValueField, v.Trivial k →
        ∀ P ∈ Algebra.adjoin k ((fun i => monomial i.1 i.2) '' s), v.gauss (c v) P ≤ 0 := by
  let price (i : ℕ × K) (v : LogValuation K ValueField) := -v.value i.2 / (i.1 : ValueField)
  have cond (i : ℕ × K) (hi : i ∈ s) (v : LogValuation K ValueField) (r : ValueField) :
      r ≤ price i v ↔ v i.2 + ↑(i.1 • r) ≤ 0 := by
    have hpos : 0 < (i.1 : ValueField) := Nat.cast_pos.mpr (pos i hi).1
    rw [v.eq_value (pos i hi).2, ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe]
    simp only [price, le_div_iff₀' hpos, nsmul_eq_mul, le_neg_iff_add_nonpos_left]
  let := hs.fintype
  have := hne.coe_sort
  let c v := Finset.univ.inf' Finset.univ_nonempty fun i : s => price i v
  refine ⟨c, PiecewiseLinear.inf' _ (fun i _ => (piecewiseLinear_value _).neg.div_natCast _), ?_, ?_⟩
  · intro v r h
    exact Finset.le_inf' _ _ fun i _ => (cond _ i.prop v r).mpr (h _ i.prop)
  intro v ht P hP
  induction hP using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, hi, rfl⟩ := h
    rw [v.gauss_monomial]
    exact (cond i hi v _).mp (Finset.inf'_le _ (Finset.mem_univ (⟨i, hi⟩ : s)))
  | algebraMap x => exact LogValuation.trivial_le _ _
  | add _ _ _ _ ha hb => exact LogValuation.map_add_le _ ha hb
  | mul _ _ _ _ ha hb => rw [LogValuation.map_mul]; exact add_nonpos ha hb

end CostAdjustment

section Seed

private lemma adapt_once (V : Submodule k K) [Module.Finite k V]
    (v : LogValuation K ValueField) [v.Trivial k] :
    ∃ s ⊆ (V : Set K), s.Finite ∧
      ∀ f ∈ V, f ∈ Submodule.span k {g ∈ s | v g ≤ v f} := by
  obtain ⟨b, hb⟩ := v.exists_adapted_basis V
  let g := V.subtype ∘ b
  refine ⟨range g, range_subset_iff.mpr (fun i => (b i).prop), finite_range _, fun f hf => ?_⟩
  let c := b.repr ⟨f, hf⟩
  have he : ∑ i, c i • g i = f := by
    simpa only [g, Function.comp_apply, c, map_sum, map_smul, Submodule.subtype_apply] using
      congrArg V.subtype (b.sum_repr ⟨f, hf⟩)
  rw [← he]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  by_cases h : c i = 0
  · rw [h, zero_smul]
    exact zero_mem _
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨mem_range_self i, ?_⟩)
  rw [v.map_sum_eq_sup (x := g) hb]
  exact le_trans (v.map_smul h _).symm.le (Finset.le_sup (f := fun i => v (c i • g i)) hi)

variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
variable (A) [Algebra.FiniteType k A] [IsFractionRing A K]
variable {ι : Type*} [Fintype ι] {y : ι → K}
local notation "p" => ringChar k

include A in
/-- A stable subspace (seed) containing any finite set. -/
private lemma exists_stable (hy : IsPBasis p y) {s : Set K} (hs : s.Finite) :
    ∃ V : Submodule k K, Module.Finite k V ∧ s ⊆ V ∧ ∀ f ∈ V, ∀ i, hy.coeff f i ∈ V := by
  obtain ⟨d, hd, hne, hc⟩ := exists_denominator A hy
  obtain ⟨a, ha, hn, hm⟩ := exists_common_denominator A hs
  obtain ⟨G⟩ : Nonempty (Generators A) := inferInstance
  obtain ⟨S, hS⟩ := (hc.mul ha).exists_filtration (mul_mem hd ha) (mul_ne_zero hne hn) G hs
    (fun f hf => by
      rw [pow_two, mul_assoc, mul_assoc d a f]
      exact mul_mem (mul_mem hd ha) (mul_mem hd (hm _ hf)))
  exact ⟨S.space 0, S.finite 0, hS, fun _ hf => S.coeff_mem (S.mono (Nat.zero_le _) hf)⟩

/-- An algebra-generating set H (the seed) admitting Cartier recurrences, with the
loss bounded as at v. -/
private lemma make_seed (hy : IsPBasis p y) (v : LogValuation K ValueField) [v.Trivial k] (B : ValueField)
    (loss : ∀ f e, v (hy.coeff f e ^ p * pMonomial y e) ≤ v f + ↑B)
    (M : Set K) (hM : M.Finite) :
    ∃ H ⊇ M, H.Finite ∧ A ≤ Algebra.adjoin k H ∧
      ∀ f ∈ H, f ∈ Submodule.span k
        {x | (∃ g ∈ H, ∃ e : ι → Fin p, x = g ^ p * pMonomial y e) ∧ v x ≤ v f + ↑B} := by
  classical
  obtain ⟨S, hS, he⟩ := Subalgebra.fg_def.mp (A.fg_iff_finiteType.mpr inferInstance)
  obtain ⟨V, _, hV, hC⟩ := exists_stable A hy (hM.union hS)
  obtain ⟨t, ht, hft, had⟩ := adapt_once V v
  let H := (M ∪ S) ∪ t
  refine ⟨H, subset_union_left.trans subset_union_left, (hM.union hS).union hft,
    he.ge.trans (Algebra.adjoin_mono (subset_union_right.trans subset_union_left)), ?_⟩
  intro f hf
  set W : Submodule k K := Submodule.span k _
  rw [← hy.pSum_coeff f, pSum_eq]
  refine W.sum_mem fun e _ => ?_
  have hv : f ∈ V := union_subset hV ht hf
  refine Submodule.span_induction («p» := fun g _ => g ^ p * pMonomial y e ∈ W)
    ?_ ?_ ?_ ?_ (had _ (hC _ hv e))
  · rintro g ⟨hg, hle⟩
    refine Submodule.subset_span ⟨⟨g, Or.inr hg, e, rfl⟩, le_trans ?_ (loss f e)⟩
    simp only [v.map_mul, v.map_pow]
    exact add_le_add_left (nsmul_le_nsmul_right hle _) _
  · rw [zero_pow (NeZero.ne _), zero_mul]
    exact W.zero_mem
  · intro g g' _ _ h h'
    rw [add_pow_char, add_mul]
    exact W.add_mem h h'
  · intro a g _ h
    rw [smul_pow, smul_mul_assoc]
    exact W.smul_mem _ h

end Seed

section Recursion

variable (σ : FormalMotion A)

private lemma denormalize (f : K) (j : ℕ) : f * (σ.taylor j f / f) = σ.taylor j f := by
  by_cases h : f = 0
  · simp [h]
  exact mul_div_cancel₀ _ h

/-- Absorb two scalars in a power of exponent at least two. -/
private lemma absorb {R : Subalgebra k K[X]} {r : ℕ} {m a b : K}
    (h : monomial r m ∈ R) (ha : monomial r (a * m) ∈ R) (hb : monomial r (b * m) ∈ R)
    {p : ℕ} (hp : 2 ≤ p) :
    monomial (p * r) (a * b * m ^ p) ∈ R := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hmul := mul_mem (mul_mem ha hb) (pow_mem h n)
  rw [monomial_mul_monomial, monomial_pow, monomial_mul_monomial,
    mul_mul_mul_comm a m b m, mul_assoc] at hmul
  rw [add_mul, two_mul, mul_comm n r, pow_add, pow_two]
  exact hmul

/-- Certify all Taylor coefficients on a recursive seed by a finite check.
The check includes extras from a ratio set `L`, to absorb recurrence costs. -/
private lemma propagate {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {H L : Set K} (hL : 1 ∈ L) (d D : ℕ)
    (seed : ∀ f ∈ H, f ∈ Submodule.span k
      {x | x / f ∈ L ∧ ∃ g ∈ H, ∃ h ∈ H, x = g ^ p * h ∧ ∀ j, D < j → σ.taylor j h = 0})
    {R : Subalgebra k K[X]}
    (base : ∀ j ≤ p * d + D, ∀ f ∈ H, ∀ b ∈ L, (b = 1 ∨ d < j) →
      monomial j (b * (σ.taylor j f / f)) ∈ R) :
    ∀ j, ∀ f ∈ H, ∀ b ∈ L, (b = 1 ∨ d < j) → monomial j (b * (σ.taylor j f / f)) ∈ R := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j ≤ p * d + D
    · exact base j hj
    intro f hf b hb _
    -- Expand f in the argument of D only (it also appears as normalizing denominator).
    refine Submodule.span_induction (p := fun x _ => monomial j (b * (σ.taylor j x / f)) ∈ R)
      ?_ ?_ ?_ ?_ (seed f hf)
    · rintro _ ⟨ha, g, hg, h, hh, rfl, cut⟩
      rw [σ.taylor_mul, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, map_sum]
      refine sum_mem ?_
      rintro ⟨l, s⟩ hls
      have hls : l + s = j := Finset.mem_antidiagonal.mp hls
      dsimp only
      rw [← div_eq_mul_inv]
      rcases lt_or_ge D s with hgt | hs
      · rw [cut _ hgt]
        simp
      by_cases hp' : p ∣ l
      · obtain ⟨r, rfl⟩ := hp'
        rw [σ.taylor_char_pow_mul]
        -- In high order j, this summand is zero unless it comes from
        -- order r again high (> d), but strictly less than j.
        have hdr : d < r := lt_of_not_ge fun he =>
          hj (hls ▸ Nat.add_le_add (Nat.mul_le_mul_left p he) hs)
        have hr : r < j := by
          have := Nat.mul_le_mul_right r hp.out.two_le
          omega
        let a := g ^ p * h / f
        let m := σ.taylor r g / g
        have hm : monomial r m ∈ R := by
          simpa only [one_mul] using ih r hr g hg 1 hL (Or.inl rfl)
        -- Pay both existing charge b and new charge a using high-order control.
        have hpow := absorb hm (ih r hr g hg a ha (Or.inr hdr))
          (ih r hr g hg b hb (Or.inr hdr)) hp.out.two_le
        have hcoeff : monomial s (σ.taylor s h / h) ∈ R := by
          simpa only [one_mul] using ih s (by omega) h hh 1 hL (Or.inl rfl)
        have eq : b * ((σ.taylor r g) ^ p * σ.taylor s h / f) = a * b * m ^ p * (σ.taylor s h / h) := by
          have hg' : g * m = σ.taylor r g := denormalize σ g r
          calc
            _ = b * ((g * m) ^ p * (h * (σ.taylor s h / h)) / f) := by rw [hg', denormalize]
            _ = _ := by unfold a; rw [mul_pow]; ring
        rw [eq, ← hls, ← monomial_mul_monomial]
        exact mul_mem hpow hcoeff
      · rw [σ.taylor_char_pow, ite_eq_right hp']
        simp
    · simp
    · intro _ _ _ _ ha hb
      rw [map_add, add_div, mul_add, map_add]
      exact add_mem ha hb
    · intro a _ _ h
      rw [map_smul, smul_div_assoc, mul_smul_comm, LinearMap.map_smul_of_tower]
      exact R.smul_mem h _

end Recursion

section FiniteTests

private lemma ratio_iff (v : LogValuation K ValueField) (x f : K) (C T : WithBot ValueField)
    (hne : f = 0 → x = 0) :
    v (x / f) + C ≤ T ↔ v x + C ≤ v f + T := by
  by_cases h : f = 0
  · simp [h, hne h]
  rw [← WithBot.add_le_add_iff_left (v.ne_bot h), ← add_assoc, ← v.map_mul, mul_div_cancel₀ _ h]

variable [Fact (ringChar k).Prime] [PerfectField k] [CharP K (ringChar k)]
variable (A) [Algebra.FiniteType k A] [IsFractionRing A K]
local notation "p" => ringChar k

/-- Fix a finite set of marks and a p-basis with Cartier loss at most `B` for `v`.
There are a finite test set `H` and a cutoff function `J` independent of the motion.
Suppose a nontrivial motion of degree at most `d` on the basis contracts on `H`
through order `J d`, with additional margin `B` above order `d`. Then it admits a cap
whose cost at `v` is at least the tested cost. -/
public theorem exists_of_finite_tests {ι : Type*} [Fintype ι] {y : ι → K} (hy : IsPBasis p y)
    (M : Set K) (hM : M.Finite) (v : LogValuation K ValueField) [v.Trivial k] (B : ValueField) (hB : 0 ≤ B)
    (loss : ∀ f e, v (hy.coeff f e ^ p * pMonomial y e) ≤ v f + ↑B) :
    ∃ H : Set K, ∃ J : ℕ → ℕ, H.Finite ∧
      ∀ σ : FormalMotion A, (∃ j, 0 < j ∧ ∃ f, σ.taylor j f ≠ 0) →
      ∀ d c, (∀ i j, d < j → σ.taylor j (y i) = 0) →
        (∀ f ∈ H, ∀ j ≤ J d, σ.weight v c j f ≤ v f ∧
          (d < j → σ.weight v c j f + ↑B ≤ v f)) →
        ∃ cap : CappedMotion A M, cap.letter = σ ∧ c ≤ cap.cost v := by
  let mon : (ι → Fin p) → K := pMonomial y
  obtain ⟨H, sub, fin, gen, seed⟩ := make_seed A hy v B loss _
    ((hM.union (finite_range y)).union (finite_range mon))
  let D (d : ℕ) := d * (Fintype.card ι * (p - 1))
  refine ⟨H, fun d => p * d + D d, fin, ?_⟩
  intro σ nontriv d c cut test
  let L₀ := image2 (· / ·) (image2 (fun g h => g ^ p * h) H H) H
  let L := {a ∈ insert 1 L₀ | v a ≤ ↑B}
  have one : 1 ∈ L := ⟨mem_insert _ _, by rw [v.map_one]; exact WithBot.coe_le_coe.mpr hB⟩
  have finiteL : L.Finite :=
    (((fin.image2 _ fin).image2 _ fin).insert _).subset fun _ ha => ha.1

  -- Finite constraints: normalized coefficients and copies charged for seed transitions.
  let s := {i : ℕ × K | 0 < i.1 ∧ i.2 ≠ 0 ∧ i.1 ≤ p * d + D d ∧
    ∃ f ∈ H, ∃ b ∈ L, (b = 1 ∨ d < i.1) ∧ i.2 = b * (σ.taylor i.1 f / f)}
  have fs : s.Finite := by
    apply (((finite_Iic (p * d + D d)).prod (fin.prod finiteL)).image
      (fun t => (t.1, t.2.2 * (σ.taylor t.1 t.2.1 / t.2.1)))).subset
    rintro ⟨j, x⟩ ⟨-, -, hj, f, hf, b, hb, -, e⟩
    exact ⟨(j, f, b), ⟨hj, hf, hb⟩, Prod.ext rfl e.symm⟩
  have ne : s.Nonempty := by
    obtain ⟨i, j, jpos, h⟩ := σ.exists_nonzero_taylor_on_basis hy nontriv
    have hj : j ≤ d := le_of_not_gt (fun he => h (cut i j he))
    have yi : y i ∈ H := sub (Or.inl (Or.inr ⟨i, rfl⟩))
    refine ⟨(j, σ.taylor j (y i) / y i), jpos, div_ne_zero h ?_,
      hj.trans (le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos p)) (Nat.le_add_right _ _)),
      y i, yi, 1, one, Or.inl rfl, (one_mul _).symm⟩
    intro e
    exact h (by rw [e, map_zero])

  let R := Algebra.adjoin k ((fun i => monomial i.1 i.2) '' s)
  -- Normalized coefficients on H lie in R by Cartier recurrence.
  have effective : ∀ f ∈ H, ∀ j, monomial j (σ.taylor j f / f) ∈ R := by
    intro f hf j
    rw [← one_mul (σ.taylor j f / f)]
    refine propagate σ («p» := p) one d (D d) ?_ ?_ j f hf 1 one (Or.inl rfl)
    · intro f hf
      refine Submodule.span_mono ?_ (seed f hf)
      rintro _ ⟨⟨g, hg, e, rfl⟩, hle⟩
      have hm : mon e ∈ H := sub (Or.inr ⟨e, rfl⟩)
      refine ⟨?_, g, hg, mon e, hm, rfl, σ.taylor_pMonomial_eq_zero cut e⟩
      refine ⟨Or.inr ⟨_, ⟨g, hg, mon e, hm, rfl⟩, f, hf, rfl⟩, ?_⟩
      by_cases h : f = 0
      · simp [h]
      rw [← WithBot.add_le_add_iff_left (v.ne_bot h), ← v.map_mul, mul_div_cancel₀ _ h]
      exact hle
    · intro j hj f hf b hb hi
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · obtain rfl := hi.resolve_right (Nat.not_lt_zero d)
        rw [one_mul, σ.taylor_zero]
        by_cases h : f = 0
        · simp [h]
        · rw [div_self h, monomial_zero_left, map_one]
          exact one_mem _
      by_cases h : b * (σ.taylor j f / f) = 0
      · rw [h, map_zero]
        exact zero_mem _
      exact Algebra.subset_adjoin ⟨(j, _), ⟨hpos, h, hj, f, hf, b, hb, hi, rfl⟩, rfl⟩

  -- Price by R. The cap protects the marks (they are in H); at v,
  -- all constraints already hold at c by the finite tests.
  obtain ⟨price, piecewiseLinear, high, bound⟩ := exists_price k fs ne (fun _ hi => ⟨hi.1, hi.2.1⟩)
  have fg : R.FG := Subalgebra.fg_def.mpr ⟨_, fs.image _, rfl⟩
  refine ⟨{
    letter := σ
    cost := price
    piecewiseLinear := piecewiseLinear
    algebraic := σ.isAlgebraic_of_cutoff hy cut
    cutoff := hasCutoff_of_fg σ R price gen fg effective bound
    bound := ?_
  }, rfl, high v c ?_⟩
  · intro u ht f hf j
    have h := bound u ht _ (effective f (sub (Or.inl (Or.inl hf))) j)
    rw [u.gauss_monomial, ratio_iff, add_zero] at h
    · exact h
    · rintro rfl
      exact map_zero _
  · rintro ⟨j, x⟩ ⟨-, -, hj, f, hf, b, hb, hi, he⟩
    dsimp at he hi ⊢
    obtain ⟨lo, hi'⟩ := test f hf j hj
    rw [he, v.map_mul, add_assoc, add_comm, add_assoc, ratio_iff, add_zero, ← add_assoc]
    · rcases hi with rfl | h
      · rwa [v.map_one, add_zero]
      exact (add_le_add_right hb.2 _).trans (hi' h)
    · rintro rfl
      exact map_zero _

end FiniteTests
end OAI.AlgebraicGeometry.Resolution.Simultaneous.CappedMotion
