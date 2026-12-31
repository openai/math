module

public import OAI.Algebra.Langlands.Resultant.Character
import OAI.Algebra.Langlands.Resultant.Equation.Screen
import OAI.Algebra.Langlands.Resultant.Equation.Matrix

/-!
# Weight via grid
-/

namespace OAI.Algebra.Langlands.Resultant.Equation
open MvPolynomial

variable {ι k : Type} [Fintype ι] {q : ℕ} [Field k] [IsAlgClosed k]

private lemma lower (hq : 0 < q) (r : Equation ι q k) (j : ι) :
    q ^ Nat.card {i // i ≠ j} ≤ r.d := by
  classical
  -- A grid of q points per coordinate, distinguished even after power.
  let b : Fin q ↪ k := Fin.valEmbedding.trans (Infinite.natEmbedding k)
  choose c hc using fun t => IsAlgClosed.exists_pow_nat_eq (b t) hq
  let I := {i // i ≠ j} → Fin q
  let x (z : I) (i : ι) := if h : i ≠ j then c (z ⟨i, h⟩) else 1
  have sep : Function.Injective (fun z i => x z i ^ q) := by
    intro z w e
    funext i
    apply b.injective
    simpa [x, i.prop, hc] using congrFun e i.val
  let F (i : ι) : MvPolynomial ι k :=
    if i = j then X j ^ q else ∏ t, (X i - C (c t) * X j)
  have hF (i) : (F i).IsHomogeneous q := by
    unfold F
    split
    · simpa using (isHomogeneous_X (R := k) j).pow q
    · simpa using IsHomogeneous.prod Finset.univ (fun t => X i - C (c t) * X j) (fun _ => 1)
        (fun t _ => (isHomogeneous_X k i).sub ((isHomogeneous_X k j).C_mul (c t)))
  let a : Idx ι q → k := fun i => (F i.1).coeff i.2.val
  have runj (y) : run (row a j) y = y j ^ q := by
    change eval y (form (q := q) (fun u => (F j).coeff u.val)) = _
    rw [form_coeff _ (hF _)]
    simp [F]
  have runi (y) i (hi : i ≠ j) : run (row a i) y = ∏ t, (y i - c t * y j) := by
    change eval y (form (q := q) (fun u => (F i).coeff u.val)) = _
    rw [form_coeff _ (hF _)]
    simp [F, hi]
  have good : ¬ Bad a := by
    rintro ⟨y, hy, e⟩
    have hj : y j = 0 := (pow_eq_zero_iff hq.ne').mp ((runj y).symm.trans (e j))
    apply hy
    funext i
    by_cases hi : i = j
    · rw [hi]; exact hj
    · specialize e i
      rw [runi _ i hi] at e
      apply (pow_eq_zero_iff hq.ne').mp
      simpa [hj] using e
  rw [show q ^ Nat.card {i // i ≠ j} = Fintype.card I by simp [I, Nat.card_eq_fintype_card]]
  refine r.many j a good x sep ?_ ?_ ?_
  · intro z e; simpa [x] using congrFun e j
  · intro z; simp [runj, x]
  · intro z i hi
    rw [runi _ _ hi]
    exact Finset.prod_eq_zero (Finset.mem_univ (z ⟨i, hi⟩)) (by simp [x, hi])

public theorem degree (hq : 0 < q) (r : Equation ι q k) :
    r.d = q ^ (Nat.card ι - 1) := by
  classical
  cases isEmpty_or_nonempty ι
  · simp [r.empty inferInstance, Nat.card_eq_fintype_card]
  · let j : ι := Classical.ofNonempty
    rw [(r.upper j).antisymm (r.lower hq j)]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = j)]

end OAI.Algebra.Langlands.Resultant.Equation
