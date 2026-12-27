module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-! ## Uniform estimates on finite families -/

variable {I : Type*} {u : I → ℝ} {J : I → Type*}

section
variable [∀ i, Fintype (J i)] {f : ∀ i, J i → ℝ}

theorem Poly.fiberSum
    (h : Poly (fun p : Sigma J => u p.1) (fun p => f p.1 p.2))
    (hc : Poly u fun i => Fintype.card (J i)) :
    Poly u fun i => ∑ j, f i j := by
  obtain ⟨P,hP⟩ := h
  apply (hc.mul ((Poly.refl u).abs.growth P)).of_le'
  intro i
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hP ⟨i,j⟩)

theorem Moderate.fiberSum
    (h : Moderate (fun p : Sigma J => u p.1) (fun p => f p.1 p.2))
    (hc : Moderate u fun i => Fintype.card (J i)) :
    Moderate u fun i => ∑ j, f i j := by
  obtain ⟨P,hP⟩ := h.bound
  apply (hc.mul ((Poly.refl u).abs.growth P).exp).of_le'
  intro i
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hP ⟨i,j⟩)

theorem Moderate.fiberProd
    (h : Moderate (fun p : Sigma J => u p.1) (fun p => f p.1 p.2))
    (hc : Poly u fun i => Fintype.card (J i)) :
    Moderate u fun i => ∏ j, f i j := by
  obtain ⟨P,hP⟩ := h.bound
  apply (hc.mul ((Poly.refl u).abs.growth P)).exp.of_le'
  intro i
  rw [Finset.abs_prod, Real.exp_nat_mul]
  simpa using Finset.prod_le_prod₀ (fun j _ => abs_nonneg _)
    (fun j (_ : j ∈ Finset.univ) => hP ⟨i,j⟩)

end

section
variable [∀ i, Finite (J i)] {K : ∀ i, J i → Type*}

theorem Poly.fiberCardSigma [∀ i j, Finite (K i j)]
    (h : Poly (fun p : Sigma J => u p.1) (fun p => Nat.card (K p.1 p.2)))
    (hc : Poly u fun i => Nat.card (J i)) :
    Poly u fun i => Nat.card (Σ j, K i j) := by
  let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
  simp only [Nat.card_sigma, Nat.cast_sum]
  exact Poly.fiberSum h (by simpa only [Nat.card_eq_fintype_card] using hc)

theorem Moderate.fiberCardSigma [∀ i j, Finite (K i j)]
    (h : Moderate (fun p : Sigma J => u p.1) (fun p => Nat.card (K p.1 p.2)))
    (hc : Moderate u fun i => Nat.card (J i)) :
    Moderate u fun i => Nat.card (Σ j, K i j) := by
  let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
  simp only [Nat.card_sigma, Nat.cast_sum]
  exact Moderate.fiberSum h (by simpa only [Nat.card_eq_fintype_card] using hc)

theorem Moderate.fiberCardPi
    (h : Moderate (fun p : Sigma J => u p.1) (fun p => Nat.card (K p.1 p.2)))
    (hc : Poly u fun i => Nat.card (J i)) :
    Moderate u fun i => Nat.card (∀ j, K i j) := by
  let : ∀ i, Fintype (J i) := fun i => Fintype.ofFinite _
  simp only [Nat.card_pi, Nat.cast_prod]
  exact Moderate.fiberProd h (by simpa only [Nat.card_eq_fintype_card] using hc)

end

section merge

variable {A : Type*} [Finite A] {K : A → Type*} {f : I → ℝ}

/-- Assemble estimates by finitely many cases. -/
theorem Poly.fiberCover (r : ∀ a, K a → I)
    (h : ∀ a, Poly (fun i => u (r a i)) (fun i => f (r a i)))
    (hs : ∀ i, ∃ a j, r a j = i) :
    Poly u f := by
  let := Fintype.ofFinite A
  choose P hP using h
  have hk (s : Finset A) : Poly u (fun i => ∑ a ∈ s, P a |u i|) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using Poly.const u 0
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((Poly.refl u).abs.growth _).add ih
  apply (hk .univ).of_le'
  intro i
  obtain ⟨a,j,rfl⟩ := hs i
  exact (hP a j).trans
    (Finset.single_le_sum (fun a _ => (P a).nonneg _) (Finset.mem_univ a))

theorem Moderate.fiberCover (r : ∀ a, K a → I)
    (h : ∀ a, Moderate (fun i => u (r a i)) (fun i => f (r a i)))
    (hs : ∀ i, ∃ a j, r a j = i) :
    Moderate u f :=
  Poly.fiberCover r h hs

end merge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
