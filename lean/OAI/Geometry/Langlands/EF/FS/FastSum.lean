module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Some finite sum and product rules

These shortcuts are for working with `finsum` and `finprod` when all types
are finite. Use along with the root lemmas:

* `finsum_congr`, `finsum_zero`, `finsum_eq_single`, `finsum_unique`,
  `finsum_comp_equiv`, ... (similarly products)
* `finsum_mul`, `mul_finsum`, `Nat.cast_finsum`.
-/

public section

namespace OAI.Geometry.Langlands.EF.FS

variable {ι κ : Type*} [Finite ι] [Finite κ]

section

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

@[to_additive]
lemma prod_const (x : M) : (∏ᶠ _ : ι, x) = x ^ Nat.card ι := by
  let := Fintype.ofFinite ι
  simp [finprod_eq_prod_of_fintype, Nat.card_eq_fintype_card]

@[to_additive]
lemma prod_mul (f g : ι → M) :
    ∏ᶠ i, f i * g i = (∏ᶠ i, f i) * ∏ᶠ i, g i :=
  finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)

@[to_additive sum_prod_type]
lemma prod_prod_type (f : ι × κ → M) :
    ∏ᶠ i, f i = ∏ᶠ i, ∏ᶠ j, f (i, j) :=
  finprod_curry _ (Set.toFinite _)

@[to_additive]
lemma prod_sum_type (f : ι ⊕ κ → M) :
    ∏ᶠ i, f i = (∏ᶠ i, f (.inl i)) * ∏ᶠ j, f (.inr j) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type]

@[to_additive]
lemma prod_sigma {K : ι → Type*} [∀ i, Finite (K i)] (f : Sigma K → M) :
    ∏ᶠ i, f i = ∏ᶠ i, ∏ᶠ j, f ⟨i, j⟩ := by
  let := Fintype.ofFinite ι
  let := fun i => Fintype.ofFinite (K i)
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sigma]

@[to_additive]
lemma prod_comm (f : ι → κ → M) :
    ∏ᶠ i, ∏ᶠ j, f i j = ∏ᶠ j, ∏ᶠ i, f i j := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  simp only [finprod_eq_prod_of_fintype]
  exact Finset.prod_comm

omit [Finite ι] [Finite κ] in
@[to_additive]
lemma prod_equiv (e : ι ≃ κ) {f : ι → M} {g : κ → M} (h : ∀ i, f i = g (e i)) :
    ∏ᶠ i, f i = ∏ᶠ j, g j :=
  (finprod_congr h).trans (finprod_comp_equiv e)

@[to_additive]
lemma prod_split (f : ι → M) (i : ι) :
    ∏ᶠ j, f j = f i * ∏ᶠ j : {j // j ≠ i}, f j := by
  rw [finprod_subtype_eq_finprod_cond]
  exact (mul_finprod_cond_ne _ (Set.toFinite _)).symm

omit [Finite ι] in
@[to_additive]
lemma prod_delta [DecidableEq ι] (f : ι → M) (i : ι) :
    (∏ᶠ j, if j = i then f j else 1) = f i := by
  rw [finprod_eq_single _ i fun j h => ite_eq_right h, ite_eq_left rfl]

@[to_additive]
lemma map_prod {G : Type*} [FunLike G M N] [MonoidHomClass G M N] (g : G) (f : ι → M) :
    g (∏ᶠ i, f i) = ∏ᶠ i, g (f i) :=
  map_finprod g (Set.toFinite _)

@[to_additive]
lemma fst_prod (f : ι → M × N) : (∏ᶠ i, f i).1 = ∏ᶠ i, (f i).1 :=
  map_prod (MonoidHom.fst _ _) _

@[to_additive]
lemma snd_prod (f : ι → M × N) : (∏ᶠ i, f i).2 = ∏ᶠ i, (f i).2 :=
  map_prod (MonoidHom.snd _ _) _

@[to_additive]
lemma prod_pair (f : ι → M) (g : ι → N) :
    ∏ᶠ i, (f i, g i) = ((∏ᶠ i, f i), ∏ᶠ i, g i) :=
  Prod.ext (fst_prod _) (snd_prod _)

lemma pow_sum (x : M) (f : ι → ℕ) : x ^ (∑ᶠ i, f i) = ∏ᶠ i, x ^ f i := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Finset.prod_pow_eq_pow_sum]

end

variable {R : Type*}

@[to_additive]
lemma prod_div [DivisionCommMonoid R] (f g : ι → R) :
    ∏ᶠ i, f i / g i = (∏ᶠ i, f i) / ∏ᶠ i, g i :=
  finprod_div_distrib (Set.toFinite _) (Set.toFinite _)

lemma prod_sum [CommSemiring R]
    {K : ι → Type*} [∀ i, Finite (K i)] (f : ∀ i, K i → R) :
    ∏ᶠ i, (∑ᶠ j, f i j) = ∑ᶠ a : ∀ i, K i, ∏ᶠ i, f i (a i) := by
  classical
  let := Fintype.ofFinite ι
  let := fun i => Fintype.ofFinite (K i)
  simp only [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype, Fintype.prod_sum]

lemma mul_sum [NonUnitalNonAssocSemiring R] (x : R) (f : ι → R) :
    x * (∑ᶠ i, f i) = ∑ᶠ i, x * f i :=
  mul_finsum' _ _ (Set.toFinite _)

lemma sum_mul [NonUnitalNonAssocSemiring R] (f : ι → R) (x : R) :
    (∑ᶠ i, f i) * x = ∑ᶠ i, f i * x :=
  finsum_mul' _ _ (Set.toFinite _)

lemma intCast_sum [Ring R] (f : ι → ℤ) :
    ((∑ᶠ i, f i : ℤ) : R) = ∑ᶠ i, (f i : R) :=
  map_sum (Int.castRingHom R) _

lemma intCast_prod [CommRing R] (f : ι → ℤ) :
    ((∏ᶠ i, f i : ℤ) : R) = ∏ᶠ i, (f i : R) :=
  map_prod (Int.castRingHom R) _

lemma sum_le [AddCommMonoid R] [PartialOrder R] [AddLeftMono R] {f g : ι → R}
    (h : ∀ i, f i ≤ g i) : ∑ᶠ i, f i ≤ ∑ᶠ i, g i :=
  finsum_le_finsum (Set.toFinite _) (Set.toFinite _) h

lemma prod_le [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R] [PosMulMono R]
    {f g : ι → R} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    ∏ᶠ i, f i ≤ ∏ᶠ i, g i :=
  finprod_le_finprod₀ (Set.toFinite _) hf (Set.toFinite _) h

lemma single_le_sum [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R] {f : ι → R}
    (h : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ ∑ᶠ i, f i :=
  single_le_finsum i (Set.toFinite _) h

lemma abs_sum_le [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] (f : ι → R) :
    |∑ᶠ i, f i| ≤ ∑ᶠ i, |f i| := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Finset.abs_sum_le_sum_abs ..

lemma abs_prod [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (f : ι → R) :
    |∏ᶠ i, f i| = ∏ᶠ i, |f i| := by
  let := Fintype.ofFinite ι
  simp only [finprod_eq_prod_of_fintype, Finset.abs_prod]

omit [Finite ι] in
lemma exists_ne_of_sum_ne [AddCommMonoid R] {f : ι → R}
    (h : ∑ᶠ i, f i ≠ 0) : ∃ i, f i ≠ 0 := by
  by_contra! hn
  exact h (by simp [hn])

lemma ne_of_prod_ne [CommMonoidWithZero R] {f : ι → R}
    (h : ∏ᶠ i, f i ≠ 0) (i : ι) : f i ≠ 0 := by
  intro hn
  exact h (by rw [prod_split f i, hn, zero_mul])

variable [AddCommMonoid R] {f : ι → R} {g : κ → R}

omit [Finite ι]

lemma sum_support (f : ι → R) : (∑ᶠ i : {i // f i ≠ 0}, f i) = ∑ᶠ i, f i :=
  (finsum_subtype_eq_finsum_cond _).trans (finsum_mem_support f)

/-- To compare two sums it suffices to give injections each way,
on supports and preserving entries. -/
lemma sum_inj_pair (a : ∀ i, f i ≠ 0 → κ) (b : ∀ j, g j ≠ 0 → ι)
    (ainj : ∀ i hi i' hi', a i hi = a i' hi' → i = i')
    (binj : ∀ j hj j' hj', b j hj = b j' hj' → j = j')
    (aeq : ∀ i hi, f i = g (a i hi)) (beq : ∀ j hj, g j = f (b j hj)) :
    ∑ᶠ i, f i = ∑ᶠ j, g j := by
  let A (i : {i // f i ≠ 0}) : {j // g j ≠ 0} :=
    ⟨a i i.2, by rw [← aeq]; exact i.2⟩
  let B (j : {j // g j ≠ 0}) : {i // f i ≠ 0} :=
    ⟨b j j.2, by rw [← beq]; exact j.2⟩
  have ai : Function.Injective A :=
    fun _ _ h => Subtype.ext (ainj _ _ _ _ (congrArg Subtype.val h))
  have bi : Function.Injective B :=
    fun _ _ h => Subtype.ext (binj _ _ _ _ (congrArg Subtype.val h))
  have asur := (Finite.surjective_of_injective (ai.comp bi)).of_comp
  rw [← sum_support f, ← sum_support g]
  exact finsum_eq_of_bijective A ⟨ai, asur⟩ fun i => aeq _ _

omit [Finite κ]

lemma sum_bij (a : ∀ i, f i ≠ 0 → κ)
    (ainj : ∀ i hi i' hi', a i hi = a i' hi' → i = i')
    (asur : ∀ j, g j ≠ 0 → ∃ i hi, a i hi = j)
    (aeq : ∀ i hi, f i = g (a i hi)) :
    ∑ᶠ i, f i = ∑ᶠ j, g j := by
  let A (i : {i // f i ≠ 0}) : {j // g j ≠ 0} :=
    ⟨a i i.2, by rw [← aeq]; exact i.2⟩
  rw [← sum_support f, ← sum_support g]
  refine finsum_eq_of_bijective A ⟨?_, ?_⟩ fun i => aeq _ _
  · exact fun _ _ h => Subtype.ext (ainj _ _ _ _ (congrArg Subtype.val h))
  · intro j
    obtain ⟨i, h, e⟩ := asur j j.2
    exact ⟨⟨i, h⟩, Subtype.ext e⟩

lemma sum_bij_inv (a : ∀ i, f i ≠ 0 → κ) (b : ∀ j, g j ≠ 0 → ι)
    (ha : ∀ i hi, f i = g (a i hi) ∧ ∀ hj, b (a i hi) hj = i)
    (hb : ∀ j hj, ∃ hi, a (b j hj) hi = j) :
    ∑ᶠ i, f i = ∑ᶠ j, g j := by
  refine sum_bij a ?_ (fun j hj => ⟨_, hb j hj⟩) fun i hi => (ha i hi).1
  intro i hi i' hi' e
  have h := (ha i hi).2
  rw [e] at h
  have hj : g (a i' hi') ≠ 0 := by rw [← (ha i' hi').1]; exact hi'
  exact (h hj).symm.trans ((ha i' hi').2 hj)

/-- Reindex by a bijection on supports (symmetric form). -/
lemma sum_inv_pair (a : ∀ i, f i ≠ 0 → κ) (b : ∀ j, g j ≠ 0 → ι)
    (ha : ∀ i hi, f i = g (a i hi) ∧ ∀ hj, b (a i hi) hj = i)
    (hb : ∀ j hj, g j = f (b j hj) ∧ ∀ hi, a (b j hj) hi = j) :
    ∑ᶠ i, f i = ∑ᶠ j, g j :=
  sum_bij_inv a b ha fun j hj =>
    ⟨by rw [← (hb j hj).1]; exact hj, (hb j hj).2 _⟩

end OAI.Geometry.Langlands.EF.FS
