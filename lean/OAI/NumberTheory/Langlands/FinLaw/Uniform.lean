module

public import OAI.NumberTheory.Langlands.FinLaw.Map

/-!
# Finite uniform sampling

Two readings (arbitrary functions) on finite uniform samples of the
same size are equidistributed iff one is the other up to a bijection
of samples. Equal-size fibers give exactly the readings which map
the uniform law to a uniform law.
-/

public section

namespace OAI.NumberTheory.Langlands.FinLaw

variable {α β γ : Type*}

noncomputable def equivOfCard [Finite α] [Finite β] (h : Nat.card α = Nat.card β) : α ≃ β :=
  letI := Fintype.ofFinite α
  letI := Fintype.ofFinite β
  Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

section

variable [Finite α] [Nonempty α]

lemma map_unif_apply (f : α → β) (y : β) :
    (unif α).map f y = Nat.card {x // f x = y} / (Nat.card α : ℝ) :=
  (map_apply ..).trans (prob_unif ..)

lemma card_fiber_map_unif (f : α → β) (y : β) :
    (Nat.card {x // f x = y} : ℝ) = (unif α).map f y * Nat.card α := by
  rw [map_unif_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

lemma mem_support_map_unif (f : α → β) (y : β) :
    y ∈ ((unif α).map f).support ↔ y ∈ Set.range f := by
  simp only [mem_support_map, mem_support_unif, true_and, Set.mem_range]

variable [Finite β] [Nonempty β]

lemma exists_equiv_of_map_unif (f : α → γ) (g : β → γ)
    (hc : Nat.card α = Nat.card β)
    (h : (unif α).map f = (unif β).map g) :
    ∃ e : α ≃ β, ∀ x, g (e x) = f x := by
  have hf (y) : Nat.card {x // f x = y} = Nat.card {x // g x = y} := by
    apply Nat.cast_injective (R := ℝ)
    rw [card_fiber_map_unif, card_fiber_map_unif, h, hc]
  exact ⟨Equiv.ofFiberEquiv (fun y => equivOfCard (hf y)), Equiv.ofFiberEquiv_map _⟩

lemma eq_unif_of_const (q : FinLaw β) (h : ∀ a b, q a = q b) : q = unif β := by
  let := Fintype.ofFinite β
  ext x
  have hx : ∑ _ : β, q x = 1 :=
    (Finset.sum_congr rfl (fun y _ => h x y)).trans q.sum_one_univ
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at hx
  rw [unif_apply]
  exact eq_inv_of_mul_eq_one_right hx

lemma map_unif_iff_card (f : α → β) :
    (unif α).map f = unif β ↔
      ∀ a b, Nat.card {x // f x = a} = Nat.card {x // f x = b} := by
  constructor
  · intro h a b
    apply Nat.cast_injective (R := ℝ)
    rw [card_fiber_map_unif, card_fiber_map_unif, h, unif_apply, unif_apply]
  · intro h
    refine eq_unif_of_const _ fun a b => ?_
    rw [map_unif_apply, map_unif_apply, h a b]

lemma surjective_of_map_unif {f : α → β} (h : (unif α).map f = unif β) :
    Function.Surjective f := by
  intro y
  have : y ∈ Set.range f := by
    rw [← mem_support_map_unif, h]
    exact mem_support_unif y
  exact this

lemma exists_prod_of_map_unif {f : α → β} (h : (unif α).map f = unif β) (y : β) :
    ∃ e : α ≃ (β × {x // f x = y}), ∀ x, (e x).1 = f x := by
  have hc := (map_unif_iff_card f).mp h
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (fun z => equivOfCard (hc z y))), fun _ => rfl⟩

lemma map_unif_fst : (unif (α × β)).map Prod.fst = unif α := by
  rw [unif_prod, map_fst_prod]

lemma map_unif_snd : (unif (α × β)).map Prod.snd = unif β := by
  rw [unif_prod, map_snd_prod]

end

end OAI.NumberTheory.Langlands.FinLaw
