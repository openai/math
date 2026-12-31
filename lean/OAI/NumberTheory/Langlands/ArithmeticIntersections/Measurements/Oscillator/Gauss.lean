module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Uses

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ τ : Type} {ι : Type*}
variable {P Q : Poly p σ} {S : Set σ} {b b' : σ → ℝ} {c : τ → ℝ} {r s : ℝ}

section Weight

variable (b : σ → ℝ) (d e : σ →₀ ℕ)

@[simp] lemma weight_zero : weight b 0 = 0 := by simp [weight]

@[simp] lemma zero_weight : weight 0 d = 0 := by simp [weight]

@[simp] lemma weight_single (x : σ) (n : ℕ) : weight b (Finsupp.single x n) = n * b x := by
  simp [weight]

lemma weight_add : weight b (d+e) = weight b d + weight b e := by
  simp [weight, Finsupp.sum_add_index', add_mul]

lemma add_weight : weight (b+b') d = weight b d + weight b' d := by
  simp [weight, mul_add, Finsupp.sum_add]

lemma weight_eq_sum [Fintype σ] : weight b d = ∑ x, d x * b x :=
  Finsupp.sum_fintype _ _ (by simp)

lemma weight_const (c : ℝ) :
    weight (fun _ ↦ c) d = (d.sum (fun _ i ↦ i) : ℕ) * c := by
  simp [weight, Finsupp.sum, Finset.sum_mul]

variable {b d}

lemma weight_mono (h : ∀ x ∈ d.support, b x ≤ b' x) :
    weight b d ≤ weight b' d :=
  Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (h x hx) (Nat.cast_nonneg _)

lemma weight_congr (h : Set.EqOn b b' d.support) :
    weight b d = weight b' d :=
  Finsupp.sum_congr fun _ hx ↦ by rw [h hx]

end Weight

lemma Gauss.coeff (h : Gauss b P r) (d : σ →₀ ℕ) :
    Grade (P.coeff d) (r - weight b d) := h d

lemma gauss_iff : Gauss b P r ↔ ∀ d ∈ P.support, Grade (P.coeff d) (r - weight b d) := by
  refine ⟨fun h d _ ↦ h d, fun h d ↦ ?_⟩
  by_cases hd : P.coeff d = 0
  · simp [hd]
  · exact h d (mem_support_iff.mpr hd)

lemma zero_gauss_iff : Gauss 0 P r ↔ ∀ d, Grade (P.coeff d) r := by simp [Gauss]

lemma Gauss.zero_grade (h : Gauss 0 P r) (d : σ →₀ ℕ) : Grade (P.coeff d) r :=
  zero_gauss_iff.mp h d

lemma Gauss.mono (h : Gauss b P r) (hle : s ≤ r) : Gauss b P s :=
  fun d ↦ (h d).mono (by gcongr)

lemma Gauss.mono_on (h : Gauss b P r) (hs : Uses P S) (hle : ∀ x ∈ S, b x ≤ b' x) :
    Gauss b' P r :=
  gauss_iff.mpr fun d hd ↦ (h d).mono (sub_le_sub_left
    (weight_mono fun _ hx ↦ hle _ (hs.support hd hx)) _)

lemma Gauss.mono_weight (h : Gauss b P r) (hle : b ≤ b') : Gauss b' P r :=
  h.mono_on uses_univ fun x _ ↦ hle x

lemma gauss_of_lt (h : ∀ s < r, Gauss b P s) : Gauss b P r := by
  intro d
  apply grade_of_lt
  intro t ht
  simpa using h _ (lt_sub_iff_add_lt.mp ht) d

@[simp] lemma gauss_zero : Gauss b (0 : Poly p σ) r := by simp [Gauss]

lemma gauss_monomial {d : σ →₀ ℕ} {a : QpBar p} (h : Grade a (r - weight b d)) :
    Gauss b (monomial d a) r := by
  classical
  intro e
  rw [coeff_monomial]
  split
  · subst e; exact h
  · exact grade_zero

lemma gauss_C {a : QpBar p} (h : Grade a r) : Gauss b (C a) r := by
  exact gauss_monomial (d := 0) (by simpa using h)

lemma gauss_one : Gauss b (1 : Poly p σ) 0 := by
  simpa using (gauss_C (b := b) (grade_one (A := QpBar p)))

lemma gauss_X (x : σ) : Gauss b (X x : Poly p σ) (b x) := by
  exact gauss_monomial (d := Finsupp.single x 1) (by simp [grade_one])

@[simp] lemma gauss_neg_iff : Gauss b (-P) r ↔ Gauss b P r := by simp [Gauss]

lemma Gauss.neg (h : Gauss b P r) : Gauss b (-P) r := gauss_neg_iff.mpr h

lemma Gauss.add (h : Gauss b P r) (h' : Gauss b Q r) : Gauss b (P+Q) r :=
  fun d ↦ (h d).add (h' d)

lemma Gauss.sub (h : Gauss b P r) (h' : Gauss b Q r) : Gauss b (P-Q) r := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma gauss_sum {t : Finset ι} {f : ι → Poly p σ}
    (h : ∀ i ∈ t, Gauss b (f i) r) : Gauss b (∑ i ∈ t, f i) r :=
  t.sum_induction f (Gauss b · r) (fun _ _ ↦ Gauss.add) gauss_zero h

lemma Gauss.mul (h : Gauss b P r) (h' : Gauss b Q s) : Gauss b (P*Q) (r+s) := by
  classical
  intro d
  rw [coeff_mul]
  refine grade_sum (fun de hde ↦ ((h de.1).mul (h' de.2)).mono ?_)
  rw [← Finset.mem_antidiagonal.mp hde, weight_add]
  exact le_of_eq (by abel)

lemma Gauss.pow (h : Gauss b P r) (n : ℕ) : Gauss b (P^n) (n*r) := by
  induction n with
  | zero => simpa using (gauss_one (p := p) (b := b))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

lemma gauss_prod {t : Finset ι} {f : ι → Poly p σ} {g : ι → ℝ}
    (h : ∀ i ∈ t, Gauss b (f i) (g i)) :
    Gauss b (∏ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (gauss_one (p := p) (b := b))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj))

lemma gauss_pow_prod {f : τ → Poly p σ} {d : τ →₀ ℕ}
    (h : ∀ x ∈ d.support, Gauss b (f x) (c x)) :
    Gauss b (d.prod fun x n ↦ f x ^ n) (weight c d) :=
  gauss_prod fun x hx ↦ (h x hx).pow _

lemma Gauss.bind_on (h : Gauss b P r) {f : σ → Poly p τ} (hs : Uses P S)
    (hf : ∀ x ∈ S, Gauss c (f x) (b x)) : Gauss c (bind₁ f P) r := by
  rw [P.as_sum, map_sum]
  apply gauss_sum
  intro d hd
  rw [bind₁_monomial]
  have hp := gauss_pow_prod (c := b) (d := d)
    (fun x hx ↦ hf x (hs.support hd hx))
  exact ((gauss_C (h d)).mul hp).mono (sub_add_cancel r _).symm.le

lemma Gauss.bind (h : Gauss b P r) {f : σ → Poly p τ}
    (hf : ∀ x, Gauss c (f x) (b x)) : Gauss c (bind₁ f P) r :=
  h.bind_on uses_univ fun x _ ↦ hf x

lemma Gauss.map_on (h : Gauss b P r) {f : Poly p σ →ₐ[QpBar p] Poly p τ} (hs : Uses P S)
    (hf : ∀ x ∈ S, Gauss c (f (X x)) (b x)) : Gauss c (f P) r := by
  rw [aeval_unique f]; exact h.bind_on (f := f ∘ X) hs hf

lemma Gauss.map (h : Gauss b P r) {f : Poly p σ →ₐ[QpBar p] Poly p τ}
    (hf : ∀ x, Gauss c (f (X x)) (b x)) : Gauss c (f P) r :=
  h.map_on uses_univ fun x _ ↦ hf x

lemma Gauss.rename_on (h : Gauss b P r) {f : σ → τ} (hs : Uses P S)
    (hf : ∀ x ∈ S, b x ≤ c (f x)) : Gauss c (rename f P) r :=
  h.map_on hs fun x hx ↦ by rw [rename_X]; exact (gauss_X _).mono (hf x hx)

lemma Gauss.rename (h : Gauss b P r) {f : σ → τ}
    (hf : ∀ x, b x ≤ c (f x)) : Gauss c (rename f P) r :=
  h.rename_on uses_univ fun x _ ↦ hf x

lemma exists_gauss (b : σ → ℝ) (P : Poly p σ) : ∃ r, Gauss b P r := by
  choose f hf using fun d ↦ exists_grade (P.coeff d)
  obtain ⟨r,hr⟩ := (P.support.finite_toSet.image (fun d ↦ f d + weight b d)).bddBelow
  exact ⟨r, gauss_iff.mpr fun d hd ↦ (hf d).mono (sub_le_iff_le_add.mpr (hr ⟨d,hd,rfl⟩))⟩

lemma exists_gauss_set {S : Set (Poly p σ)} (hS : S.Finite) (b : σ → ℝ) :
    ∃ r, ∀ P ∈ S, Gauss b P r := by
  choose f hf using exists_gauss (p := p) b
  obtain ⟨r,hr⟩ := (hS.image f).bddBelow
  exact ⟨r, fun P h ↦ (hf P).mono (hr ⟨_,h,rfl⟩)⟩

lemma exists_gauss_all [Finite ι] (b : σ → ℝ) (P : ι → Poly p σ) :
    ∃ r, ∀ i, Gauss b (P i) r := by
  simpa using exists_gauss_set (Set.finite_range P) b

/-- Weight change with degree bound. -/
lemma Gauss.reweight_on (h : Gauss b P r) (hs : Uses P S)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x ∈ S, b x ≤ b' x + C)
    {D : ℕ} (hD : P.totalDegree ≤ D) : Gauss b' P (r - D * C) := by
  apply gauss_iff.mpr
  intro d hd
  apply (h d).mono
  have h₁ : weight b d ≤ weight (b' + fun _ ↦ C) d :=
    weight_mono fun _ hx ↦ hc _ (hs.support hd hx)
  rw [add_weight, weight_const] at h₁
  rw [sub_sub, add_comm]
  apply sub_le_sub_left
  refine h₁.trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree hd).trans hD) hC

lemma Gauss.reweight (h : Gauss b P r)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ x, b x ≤ b' x + C)
    {D : ℕ} (hD : P.totalDegree ≤ D) : Gauss b' P (r - D * C) :=
  h.reweight_on uses_univ hC (fun x _ ↦ hc x) hD

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
