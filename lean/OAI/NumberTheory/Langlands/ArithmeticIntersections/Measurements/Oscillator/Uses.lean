module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Polynomial

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ τ : Type} {ι : Type*}
variable {P Q : Poly p σ} {S S' : Set σ} {T : Set τ}

lemma Uses.mono (h : Uses P S) (hle : S ⊆ S') : Uses P S' :=
  fun x hx ↦ hle (h x hx)

lemma Uses.inter (h : Uses P S) (h' : Uses P S') : Uses P (S ∩ S') :=
  fun x hx ↦ ⟨h x hx, h' x hx⟩

@[simp] lemma uses_univ : Uses P Set.univ := fun _ _ ↦ trivial

lemma uses_vars (P : Poly p σ) : Uses P P.vars := fun _ h ↦ h

lemma Uses.support (h : Uses P S) {d : σ →₀ ℕ} (hd : d ∈ P.support) :
    (d.support : Set σ) ⊆ S :=
  fun _ hx ↦ h _ (support_subset_vars_of_mem_support hd hx)

lemma uses_iff : Uses P S ↔ ∀ d ∈ P.support, (d.support : Set σ) ⊆ S := by
  refine ⟨fun h _ hd ↦ h.support hd, fun h x hx ↦ ?_⟩
  obtain ⟨d,hd,hx⟩ := (mem_vars_iff_mem_support _).mp hx
  exact h d hd hx

@[simp] lemma uses_empty :
    Uses P ∅ ↔ P = C (P.coeff 0) := by
  rw [← vars_eq_empty_iff_eq_C, Finset.eq_empty_iff_forall_notMem]
  rfl

@[simp] lemma uses_X {x : σ} : Uses (p := p) (X x) S ↔ x ∈ S := by
  simp [Uses]

@[simp] lemma uses_C (a : QpBar p) : Uses (C a) S := by simp [Uses]

@[simp] lemma uses_zero : Uses (p := p) 0 S := by simp [Uses]

@[simp] lemma uses_one : Uses (p := p) 1 S := by simp [Uses]

lemma uses_monomial {d : σ →₀ ℕ} {a : QpBar p} (hd : (d.support : Set σ) ⊆ S) :
    Uses (monomial d a) S := by
  by_cases ha : a = 0
  · simp [ha]
  rw [Uses, vars_monomial ha]
  exact fun _ hx ↦ hd hx

lemma Uses.add (h : Uses P S) (h' : Uses Q S) : Uses (P + Q) S := by
  classical
  intro x hx
  exact (Finset.mem_union.mp (vars_add_subset P Q hx)).elim (h x) (h' x)

lemma Uses.neg (h : Uses P S) : Uses (-P) S := by
  rwa [Uses, vars_neg]

lemma Uses.sub (h : Uses P S) (h' : Uses Q S) : Uses (P - Q) S := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma Uses.mul (h : Uses P S) (h' : Uses Q S) : Uses (P * Q) S := by
  classical
  intro x hx
  exact (Finset.mem_union.mp (vars_mul P Q hx)).elim (h x) (h' x)

lemma Uses.pow (h : Uses P S) (n : ℕ) : Uses (P ^ n) S :=
  fun _ hx ↦ h _ (vars_pow _ _ hx)

lemma uses_sum {s : Finset ι} {f : ι → Poly p σ} (h : ∀ i ∈ s, Uses (f i) S) :
    Uses (∑ i ∈ s, f i) S :=
  s.sum_induction f (Uses · S) (fun _ _ ↦ Uses.add) uses_zero h

lemma uses_prod {s : Finset ι} {f : ι → Poly p σ} (h : ∀ i ∈ s, Uses (f i) S) :
    Uses (∏ i ∈ s, f i) S :=
  s.prod_induction f (Uses · S) (fun _ _ ↦ Uses.mul) uses_one h

lemma Uses.rename (h : Uses P S) {f : σ → τ} (hf : Set.MapsTo f S T) :
    Uses (rename f P) T := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_vars_rename _ _ hy
  exact hf (h _ hx)

lemma Uses.bind (h : Uses P S) {f : σ → Poly p τ} (hf : ∀ x ∈ S, Uses (f x) T) :
    Uses (bind₁ f P) T := by
  classical
  intro y hy
  obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp (vars_bind₁ f P hy)
  exact hf x (h x hx) y hy

lemma Uses.map (h : Uses P S) {f : Poly p σ →ₐ[QpBar p] Poly p τ}
    (hf : ∀ x ∈ S, Uses (f (X x)) T) : Uses (f P) T := by
  rw [aeval_unique f]
  exact h.bind (f := f ∘ X) hf

lemma Uses.congr (h : Uses P S) {A : Type*} [CommSemiring A] [Algebra (QpBar p) A]
    {f g : Poly p σ →ₐ[QpBar p] A} (hfg : ∀ x ∈ S, f (X x) = g (X x)) :
    f P = g P := by
  refine hom_congr_vars (f₁ := f.toRingHom) (f₂ := g.toRingHom) ?_
    (fun x hx _ ↦ hfg x (h x hx)) rfl
  exact RingHom.ext fun a ↦ (f.commutes a).trans (g.commutes a).symm

lemma Uses.fixed (h : Uses P S) {f : Poly p σ →ₐ[QpBar p] Poly p σ}
    (hf : ∀ x ∈ S, f (X x) = X x) : f P = P :=
  h.congr (g := .id _ _) hf

lemma Uses.bind_congr (h : Uses P S) {f g : σ → Poly p τ} (he : Set.EqOn f g S) :
    bind₁ f P = bind₁ g P :=
  h.congr fun x hx ↦ by simp [he hx]

lemma Uses.rename_congr (h : Uses P S) {f g : σ → τ} (he : Set.EqOn f g S) :
    MvPolynomial.rename f P = MvPolynomial.rename g P :=
  h.congr fun x hx ↦ by simp [he hx]

lemma Uses.rename_self (h : Uses P S) {f : σ → σ} (he : Set.EqOn f id S) :
    MvPolynomial.rename f P = P := by
  simpa using h.rename_congr he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
