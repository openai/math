module

public import OAI.NumberTheory.Langlands.FinLaw.Map

/-!
# Independent product of finitely many laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FinLaw

variable {ι κ : Type*} {α β : ι → Type*}

section

variable (p : ∀ i, FinLaw (α i))

open scoped Classical in
/-- Independent product. -/
def pi [Finite ι] (p : ∀ i, FinLaw (α i)) : FinLaw (∀ i, α i) :=
  letI := Fintype.ofFinite ι
  { mass := fun x => ∏ i, p i (x i)
    support := Fintype.piFinset fun i => (p i).support
    nonneg := fun _ => Finset.prod_nonneg fun i _ => (p i).nonneg _
    sum_one := by
      rw [← Finset.prod_univ_sum _ (fun i => ⇑(p i))]
      simp [FinLaw.sum_one]
    mem_support := by
      intro x
      rw [Fintype.mem_piFinset]
      constructor
      · exact fun h => Finset.prod_pos fun i _ => (p i).pos (h i)
      · intro hx i
        by_contra hi
        exact hx.ne' (Finset.prod_eq_zero (Finset.mem_univ i) ((p i).eq_zero hi)) }

lemma pi_apply [Fintype ι] (x) : pi p x = ∏ i, p i (x i) := by
  unfold pi
  dsimp
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

lemma mem_support_pi [Finite ι] (x) : x ∈ (pi p).support ↔ ∀ i, x i ∈ (p i).support := by
  classical
  let := Fintype.ofFinite ι
  exact Fintype.mem_piFinset

lemma support_pi [Fintype ι] [DecidableEq ι] :
    (pi p).support = Fintype.piFinset fun i => (p i).support :=
  Finset.ext fun _ => by rw [mem_support_pi, Fintype.mem_piFinset]

lemma expect_prod_pi [Fintype ι] (f : ∀ i, α i → ℝ) :
    (pi p).expect (fun x => ∏ i, f i (x i)) = ∏ i, (p i).expect (f i) := by
  classical
  simp only [expect_def, pi_apply, support_pi, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum _ (fun i y => p i y * f i y)]

/-- Determine a product from expectations. -/
lemma eq_pi [Fintype ι] (q : FinLaw (∀ i, α i))
    (h : ∀ (f : ∀ i, α i → ℝ),
      q.expect (fun x => ∏ i, f i (x i)) = ∏ i, (p i).expect (f i)) :
    q = pi p := by
  classical
  refine ext fun x => ?_
  rw [← prob_singleton, ← prob_singleton (pi p), prob_eq_expect, prob_eq_expect]
  have hi (y : ∀ i, α i) :
      (if y ∈ ({x} : Set _) then (1:ℝ) else 0) = ∏ i, if y i = x i then 1 else 0 := by
    rw [Finset.prod_ite_zero]
    simp [← funext_iff]
  simp_rw [hi]
  let f : ∀ i, α i → ℝ := fun i a => if a = x i then 1 else 0
  exact (h f).trans (expect_prod_pi p f).symm

lemma expect_reindex_pi [Finite ι] [Fintype κ] (e : κ → ι) (he : Function.Injective e)
    (f : ∀ j, α (e j) → ℝ) :
    (pi p).expect (fun x => ∏ j, f j (x (e j))) = ∏ j, (p (e j)).expect (f j) := by
  let := Fintype.ofFinite ι
  have hex (i) : ∃ g : α i → ℝ,
      (∀ j, e j = i → HEq (f j) g) ∧ (i ∉ Set.range e → g = fun _ => 1) := by
    by_cases h : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := h
      exact ⟨f j, fun k hk => by rw [he hk], fun hn => False.elim (hn ⟨j,rfl⟩)⟩
    · exact ⟨fun _ => 1, fun j hj => False.elim (h ⟨j,hj⟩), fun _ => rfl⟩
  choose g hg hone using hex
  have hfg (j) : f j = g (e j) := eq_of_heq (hg _ j rfl)
  calc
    _ = (pi p).expect (fun x => ∏ i, g i (x i)) :=
      (pi p).expect_congr fun _ _ => Fintype.prod_of_injective e he _ _
        (fun i hi => by rw [hone i hi]) (fun j => by rw [hfg])
    _ = ∏ i, (p i).expect (g i) := expect_prod_pi p g
    _ = _ := Eq.symm <| Fintype.prod_of_injective e he _ _
      (fun i hi => by rw [hone i hi, expect_const]) (fun j => by rw [hfg])

variable [Finite ι] [Finite κ]

lemma map_reindex_pi (e : κ → ι) (he : Function.Injective e) :
    (pi p).map (fun x j => x (e j)) = pi (fun j => p (e j)) := by
  let := Fintype.ofFinite κ
  exact eq_pi _ _ fun f => (expect_map ..).trans (expect_reindex_pi p e he f)

lemma map_pi (X : ∀ i, α i → β i) :
    (pi p).map (fun x i => X i (x i)) = pi (fun i => (p i).map (X i)) := by
  let := Fintype.ofFinite ι
  apply eq_pi
  intro f
  simp only [expect_map]
  exact expect_prod_pi p (fun i a => f i (X i a))

lemma expect_eval_pi (i) (f : α i → ℝ) :
    (pi p).expect (fun x => f (x i)) = (p i).expect f := by
  simpa using expect_reindex_pi p (fun _ : Unit => i)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => f)

@[simp] lemma map_eval_pi (i) : (pi p).map (fun x => x i) = p i :=
  ext_expect fun f => (expect_map ..).trans (expect_eval_pi p i f)

lemma bind_pi (q : ∀ i, α i → FinLaw (β i)) :
    (pi p).bind (fun x => pi (fun i => q i (x i))) = pi (fun i => (p i).bind (q i)) := by
  let := Fintype.ofFinite ι
  apply eq_pi
  intro f
  simp only [expect_bind, expect_prod_pi]
  exact expect_prod_pi p (fun i a => (q i a).expect (f i))

lemma unif_pi (α : ι → Type*) [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] :
    unif (∀ i, α i) = pi (fun i => unif (α i)) := by
  let := Fintype.ofFinite ι
  ext x
  rw [unif_apply, pi_apply, Nat.card_pi, Nat.cast_prod]
  simp only [unif_apply, Finset.prod_inv_distrib]

variable [DecidableEq ι]

lemma bind_update_pi (i) (q : FinLaw (α i)) :
    (pi p).bind (fun x => q.map (fun y => Function.update x i y)) =
      pi (Function.update p i q) := by
  let := Fintype.ofFinite ι
  apply eq_pi
  intro f
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [expect_bind, expect_map, Function.update_self]
  have h (x : ∀ i, α i) (y) :
      ∏ j, f j (Function.update x i y j) =
        f i y * ∏ j : {j // j ≠ i}, f j (x j) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j _ => by rw [Function.update_of_ne j.property])
  simp_rw [h, expect_mul_const, expect_const_mul]
  rw [expect_reindex_pi p Subtype.val Subtype.val_injective (fun j : {j // j ≠ i} => f j)]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Function.update_of_ne j.property]

lemma expect_update_pi (i) (q : FinLaw (α i)) (f) :
    (pi (Function.update p i q)).expect f =
      (pi p).expect (fun x => q.expect (fun y => f (Function.update x i y))) := by
  rw [← bind_update_pi]
  simp only [expect_bind, expect_map]

end

end OAI.NumberTheory.Langlands.FinLaw
