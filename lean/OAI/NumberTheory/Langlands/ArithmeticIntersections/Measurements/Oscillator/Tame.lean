module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Defined
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
Calculus of polynomial growth at ordinary scales.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Filter MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ τ : Type} {ι : Type*}

lemma degree_bind_on {P : Poly p σ} {f : σ → Poly p τ} {S : Set σ} {D : ℕ}
    (hs : Uses P S) (hf : ∀ x ∈ S, (f x).totalDegree ≤ D) :
    (bind₁ f P).totalDegree ≤ P.totalDegree * D := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans (le_trans ?_
    (Nat.mul_le_mul_right D (le_totalDegree hd)))
  rw [Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx ↦ (totalDegree_pow ..).trans
    (Nat.mul_le_mul_left _ (hf x (hs.support hd hx)))

/-- Three bounds needed to prove a polynomial family tame, bundled and
with a common parameter `n` (which should be `O(K)`). -/
structure PolyBound (E : IntermediateField ℚ_[p] (QpBar p)) (n : ℕ)
    (P : Poly p σ) : Prop where
  degree : P.totalDegree ≤ n
  gauss : Gauss 0 P (-n)
  defined : Defined E P

variable {P Q : Poly p σ} {E : IntermediateField ℚ_[p] (QpBar p)} {n m : ℕ}

lemma PolyBound.mono (h : PolyBound E n P) (hn : n ≤ m) : PolyBound E m P :=
  ⟨h.degree.trans hn, h.gauss.mono (by gcongr), h.defined⟩

lemma bound_zero : PolyBound E n (0 : Poly p σ) :=
  ⟨by simp, gauss_zero, defined_zero⟩

lemma bound_one : PolyBound E n (1 : Poly p σ) :=
  ⟨by simp, gauss_one.mono (by simp), defined_one⟩

lemma bound_X {x : σ} : PolyBound E 1 (X x) :=
  ⟨by simp, (gauss_X _).mono (by simp), defined_X⟩

lemma bound_C {a : QpBar p} (hg : Grade a (-n)) (he : a ∈ E) :
    PolyBound E n (C a : Poly p σ) :=
  ⟨by simp, gauss_C hg, defined_C he⟩

lemma PolyBound.add (h : PolyBound E n P) (h' : PolyBound E n Q) :
    PolyBound E n (P+Q) :=
  ⟨(totalDegree_add ..).trans (max_le h.degree h'.degree),
    h.gauss.add h'.gauss, h.defined.add h'.defined⟩

lemma PolyBound.neg (h : PolyBound E n P) : PolyBound E n (-P) :=
  ⟨by simpa using h.degree, h.gauss.neg, h.defined.neg⟩

lemma PolyBound.sub (h : PolyBound E n P) (h' : PolyBound E n Q) :
    PolyBound E n (P-Q) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma PolyBound.mul (h : PolyBound E n P) (h' : PolyBound E m Q) :
    PolyBound E (n+m) (P*Q) :=
  ⟨(totalDegree_mul ..).trans (Nat.add_le_add h.degree h'.degree),
    by rw [Nat.cast_add,neg_add]; exact h.gauss.mul h'.gauss,
    h.defined.mul h'.defined⟩

lemma PolyBound.pow (h : PolyBound E n P) (k : ℕ) :
    PolyBound E (k*n) (P^k) := by
  induction k with
  | zero => rw [pow_zero]; exact bound_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

lemma bound_sum {s : Finset ι} {P : ι → Poly p σ}
    (h : ∀ i ∈ s, PolyBound E n (P i)) : PolyBound E n (∑ i ∈ s, P i) :=
  s.sum_induction P (PolyBound E n) (fun _ _ ↦ PolyBound.add) bound_zero h

lemma bound_prod {s : Finset ι} {P : ι → Poly p σ} {n : ι → ℕ}
    (h : ∀ i ∈ s, PolyBound E (n i) (P i)) :
    PolyBound E (∑ i ∈ s, n i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact bound_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj))

lemma PolyBound.bind_on (h : PolyBound E n P) {f : σ → Poly p τ} {S : Set σ}
    (hs : Uses P S) (hf : ∀ x ∈ S, PolyBound E m (f x)) :
    PolyBound E (n * (m+1)) (bind₁ f P) where
  degree := (degree_bind_on hs (fun x hx ↦ (hf x hx).degree)).trans
    (Nat.mul_le_mul h.degree (Nat.le_succ m))
  gauss := by
    have hg := h.gauss.reweight (b' := fun _ ↦ -m) (Nat.cast_nonneg m)
      (fun _ ↦ by simp) h.degree
    refine ((hg.bind_on hs (fun x hx ↦ (hf x hx).gauss))).mono ?_
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    apply le_of_eq; ring
  defined := h.defined.bind_on hs fun x hx ↦ (hf x hx).defined

lemma PolyBound.bind (h : PolyBound E n P) {f : σ → Poly p τ}
    (hf : ∀ x, PolyBound E m (f x)) : PolyBound E (n * (m+1)) (bind₁ f P) :=
  h.bind_on uses_univ fun x _ ↦ hf x

lemma PolyBound.map (h : PolyBound E n P) {f : Poly p σ →ₐ[QpBar p] Poly p τ}
    (hf : ∀ x, PolyBound E m (f (X x))) : PolyBound E (n * (m+1)) (f P) := by
  rw [aeval_unique f]
  exact h.bind (f := f ∘ X) hf

lemma PolyBound.rename (h : PolyBound E n P) (f : σ → τ) :
    PolyBound E n (rename f P) :=
  ⟨(totalDegree_rename_le ..).trans h.degree, h.gauss.rename (fun _ ↦ le_rfl),
    h.defined.rename f⟩

lemma eventually_polyBound (P : Poly p σ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ E in stages p, PolyBound E n P := by
  obtain ⟨d,hd⟩ := exists_gauss 0 P
  obtain ⟨n,hn⟩ := exists_nat_gt (-d)
  filter_upwards [eventually_ge_atTop P.totalDegree, eventually_ge_atTop n] with k hk hnk
  filter_upwards [eventually_defined P] with E hE
  exact ⟨hk, hd.mono (neg_le.mp ((le_of_lt hn).trans (by exact_mod_cast hnk))), hE⟩

lemma eventually_polyBound_finite [Finite ι] (P : ι → Poly p σ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ E in stages p, ∀ x, PolyBound E n (P x) := by
  simp only [eventually_all]
  exact fun _ ↦ eventually_polyBound _

variable {s : Scale} {S T : s.ι → Set (Poly p σ)}

lemma Tame.bound (h : Tame s S) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ E in stages p, ∀ᶠ i in s.U,
      ∀ P ∈ S i, PolyBound E (D * s.K i) P := by
  obtain ⟨D₀,hD₀⟩ := h.degree
  obtain ⟨r,hr⟩ := h.grade
  obtain ⟨n,hn⟩ := exists_nat_gt (-r)
  filter_upwards [eventually_ge_atTop D₀,eventually_ge_atTop n] with D hD hnD
  filter_upwards [h.defined] with E hE
  filter_upwards [hE,hD₀,hr] with i he hd hg P hP
  refine ⟨(hd P hP).trans (Nat.mul_le_mul_right _ hD), (hg P hP).mono ?_, he P hP⟩
  rw [Nat.cast_mul, ← neg_mul]
  exact mul_le_mul_of_nonneg_right
    (neg_le.mp (hn.le.trans (by exact_mod_cast hnD))) (Nat.cast_nonneg _)

lemma tame_of_bound (D : ℕ)
    (h : ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ P ∈ S i, PolyBound E (D * s.K i) P) :
    Tame s S := by
  obtain ⟨E,hE⟩ := h.exists
  refine ⟨⟨D,?_⟩, ⟨-D,?_⟩, ?_⟩
  · exact hE.mono fun _ hi _ hP ↦ (hi _ hP).degree
  · filter_upwards [hE] with i hi P hP
    rw [neg_mul, ← Nat.cast_mul]
    exact (hi P hP).gauss
  · exact h.mono fun _ he ↦ he.mono fun _ hi _ hP ↦ (hi _ hP).defined

lemma Tame.mono (h : Tame s S) (hle : ∀ᶠ i in s.U, T i ⊆ S i) : Tame s T := by
  obtain ⟨D,hD⟩ := h.bound.exists
  exact tame_of_bound D (hD.mono fun _ he ↦
    (he.and hle).mono fun _ hi _ hP ↦ hi.1 _ (hi.2 hP))

lemma Tame.subset (h : Tame s S) (hle : ∀ i, T i ⊆ S i) : Tame s T :=
  h.mono (.of_forall hle)

lemma Tame.union (h : Tame s S) (h' : Tame s T) : Tame s (fun i ↦ S i ∪ T i) := by
  obtain ⟨D,hD,hD'⟩ := (h.bound.and h'.bound).exists
  apply tame_of_bound D
  filter_upwards [hD,hD'] with E he he'
  filter_upwards [he,he'] with i hi hi' P hp
  exact hp.elim (hi P) (hi' P)

lemma tame_empty : Tame s (fun _ ↦ (∅ : Set (Poly p σ))) :=
  tame_of_bound 0 (by simp)

lemma tame_iUnion [Finite ι] {S : ι → s.ι → Set (Poly p σ)}
    (h : ∀ x, Tame s (S x)) : Tame s (fun i ↦ ⋃ x, S x i) := by
  obtain ⟨D,hD⟩ := (eventually_all.mpr fun x ↦ (h x).bound).exists
  apply tame_of_bound D
  filter_upwards [eventually_all.mpr hD] with E he
  filter_upwards [eventually_all.mpr he] with i hi P hp
  obtain ⟨x,hp⟩ := Set.mem_iUnion.mp hp
  exact hi x P hp

lemma tame_range [Finite ι] {P : s.ι → ι → Poly p σ}
    (h : ∀ x, Tame s (fun i ↦ {P i x})) : Tame s (fun i ↦ Set.range (P i)) :=
  (tame_iUnion h).subset fun _ _ hq ↦ by
    obtain ⟨x,rfl⟩ := hq
    exact Set.mem_iUnion.mpr ⟨x,rfl⟩

lemma tame_const (P : Poly p σ) : Tame s (fun _ ↦ {P}) := by
  obtain ⟨D,hD⟩ := (eventually_polyBound P).exists
  exact tame_of_bound D (hD.mono fun _ he ↦ .of_forall fun i Q hq ↦
    (Set.mem_singleton_iff.mp hq).symm ▸ he.mono (Nat.le_mul_of_pos_right _ (s.K_pos i)))

lemma tame_finite {S : Set (Poly p σ)} (h : S.Finite) : Tame s (fun _ ↦ S) := by
  have := h.fintype
  exact (tame_range (s := s) (P := fun _ ↦ ((↑) : S → Poly p σ))
    (fun x ↦ tame_const x.val)).subset fun _ _ hp ↦ ⟨⟨_,hp⟩,rfl⟩

open scoped Pointwise in
lemma Tame.add (h : Tame s S) (h' : Tame s T) : Tame s (fun i ↦ S i + T i) := by
  obtain ⟨D,hD,hD'⟩ := (h.bound.and h'.bound).exists
  apply tame_of_bound D
  filter_upwards [hD,hD'] with E he he'
  filter_upwards [he,he'] with i hi hi' P hp
  obtain ⟨_,ha,_,hb,rfl⟩ := hp
  exact (hi _ ha).add (hi' _ hb)

open scoped Pointwise in
lemma Tame.mul (h : Tame s S) (h' : Tame s T) : Tame s (fun i ↦ S i * T i) := by
  obtain ⟨D,hD⟩ := h.bound.exists
  obtain ⟨D',hD'⟩ := h'.bound.exists
  apply tame_of_bound (D+D')
  filter_upwards [hD,hD'] with E he he'
  filter_upwards [he,he'] with i hi hi' P hp
  obtain ⟨_,ha,_,hb,rfl⟩ := hp
  rw [add_mul]; exact (hi _ ha).mul (hi' _ hb)

lemma Tame.neg (h : Tame s S) : Tame s (fun i ↦ Neg.neg '' S i) := by
  obtain ⟨D,hD⟩ := h.bound.exists
  apply tame_of_bound D
  filter_upwards [hD] with E he
  filter_upwards [he] with i hi P hp
  obtain ⟨_,ha,rfl⟩ := hp
  exact (hi _ ha).neg

lemma Tame.rename (h : Tame s S) (f : σ → τ) :
    Tame s (fun i ↦ MvPolynomial.rename f '' S i) := by
  obtain ⟨D,hD⟩ := h.bound.exists
  apply tame_of_bound D
  filter_upwards [hD] with E he
  filter_upwards [he] with i hi P hp
  obtain ⟨_,ha,rfl⟩ := hp
  exact (hi _ ha).rename f

lemma Tame.map (h : Tame s S) {f : Poly p σ →ₐ[QpBar p] Poly p τ}
    (hf : ∃ n, ∀ᶠ E in stages p, ∀ x, PolyBound E n (f (X x))) :
    Tame s (fun i ↦ f '' S i) := by
  obtain ⟨D,hD⟩ := h.bound.exists
  obtain ⟨n,hn⟩ := hf
  apply tame_of_bound (D*(n+1))
  filter_upwards [hD,hn] with E he hE
  filter_upwards [he] with i hi P hp
  obtain ⟨_,ha,rfl⟩ := hp
  rw [mul_right_comm]
  exact (hi _ ha).map hE

lemma Tame.map_finite (h : Tame s S) [Finite σ] (f : Poly p σ →ₐ[QpBar p] Poly p τ) :
    Tame s (fun i ↦ f '' S i) :=
  h.map (eventually_polyBound_finite _).exists

lemma Tame.bind (h : Tame s S) [Finite σ] (f : σ → Poly p τ) :
    Tame s (fun i ↦ bind₁ f '' S i) :=
  h.map_finite _

lemma Tame.map_cofinite (h : Tame s S) {f : Poly p σ →ₐ[QpBar p] Poly p σ}
    {d : Finset σ} (hd : ∀ x ∉ d, f (X x) = X x) :
    Tame s (fun i ↦ f '' S i) := by
  apply h.map
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop 1).and
    (eventually_polyBound_finite fun x : d ↦ f (X x))).exists
  refine ⟨n, he.mono fun E hE x ↦ ?_⟩
  by_cases hx : x ∈ d
  · exact hE ⟨x,hx⟩
  · rw [hd x hx]; exact bound_X.mono hn

lemma tame_powers (P : Poly p σ) (D : ℕ) :
    Tame s (fun i ↦ {Q | ∃ n : ℕ, n ≤ D * s.K i ∧ Q = P ^ n}) := by
  obtain ⟨m,hm⟩ := (eventually_polyBound P).exists
  apply tame_of_bound (D * m)
  filter_upwards [hm] with E he
  refine .of_forall fun i Q hq ↦ ?_
  obtain ⟨n,hn,rfl⟩ := hq
  rw [mul_right_comm]
  exact (he.pow n).mono (Nat.mul_le_mul_right _ hn)

lemma tame_pow (P : Poly p σ) {n : s.ι → ℕ}
    (hn : ∃ D, ∀ᶠ i in s.U, n i ≤ D * s.K i) :
    Tame s (fun i ↦ {P ^ n i}) := by
  obtain ⟨D,hD⟩ := hn
  exact (tame_powers P D).mono (hD.mono fun _ hi _ hq ↦ ⟨_,hi,hq⟩)

section Singleton
variable {P Q : s.ι → Poly p σ}

lemma Tame.mul_singleton (h : Tame s (fun i ↦ {P i})) (h' : Tame s (fun i ↦ {Q i})) :
    Tame s (fun i ↦ {P i * Q i}) := by simpa using h.mul h'

lemma Tame.add_singleton (h : Tame s (fun i ↦ {P i})) (h' : Tame s (fun i ↦ {Q i})) :
    Tame s (fun i ↦ {P i + Q i}) := by simpa using h.add h'

lemma Tame.rename_singleton (h : Tame s (fun i ↦ {P i})) (f : σ → τ) :
    Tame s (fun i ↦ {MvPolynomial.rename f (P i)}) := by simpa using h.rename f

lemma tame_prod_singleton {d : Finset ι} {P : ι → s.ι → Poly p σ}
    (h : ∀ x ∈ d, Tame s (fun i ↦ {P x i})) :
    Tame s (fun i ↦ {∏ x ∈ d, P x i}) := by
  classical
  induction d using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tame_const _
  | insert x d hx ih =>
    simp only [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self ..)).mul_singleton
      (ih fun _ hy ↦ h _ (Finset.mem_insert_of_mem hy))

end Singleton

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
