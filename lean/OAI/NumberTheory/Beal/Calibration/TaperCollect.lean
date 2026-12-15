module

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.Taper
open ProbeCalculus Cone

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
  {J : Type*} {R : J → Read L A} {e : J → ℝ} {T : Read L A}

private theorem collect' {s : Finset J}
    (h : ∀ j ∈ s, (R j).UB T (Asymptotic.const u (e j))) :
    (s.sup R).UB T (Asymptotic.const u (s.sum e)) := by
  rw [map_sum]
  exact (Read.ub_finset_sup h).mono le_rfl (Finset.sup_le fun _ _ => le_rfl)

variable [Fintype J]

theorem collect (h : ∀ j, (R j).UB T (Asymptotic.const u (e j))) :
    (Finset.univ.sup R).UB T (Asymptotic.const u (∑ j, e j)) :=
  collect' (fun j _ => h j)

theorem collect_const {c : ℝ} (h : ∀ j, (R j).UB T (Asymptotic.const u c)) :
    (Finset.univ.sup R).UB T (Asymptotic.const u (Fintype.card J * c)) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using collect h

/-- Buy all requests, putting one of them last to claim a rebate. -/
theorem last_rebate {b : ℝ} (j : J)
    (h : ∀ i, (R i).UB T (Asymptotic.const u (e i)))
    (h' : ∀ S, T ≤ S → (∀ i, i ≠ j → R i ≤ S) →
      (R j).UB S (Asymptotic.const u (e j - b))) :
    (Finset.univ.sup R).UB T (Asymptotic.const u ((∑ i, e i) - b)) := by
  classical
  let s := Finset.univ.erase j
  let S := T ⊔ s.sup R
  have h1 : S.UB T (Asymptotic.const u (s.sum e)) := by
    simpa only [S, sup_idem] using (collect' (s := s) (fun i _ => h i)).sup_left T
  have h2 : (R j ⊔ s.sup R).UB S (Asymptotic.const u (e j - b)) := by
    have k := h' S le_sup_left fun i hi =>
      le_sup_of_le_right (Finset.le_sup (by simp [s, hi]))
    exact (k.sup_right _).mono le_rfl (sup_le le_rfl le_sup_right)
  rw [show Finset.univ = insert j s by simp [s],
    Finset.sup_insert, Finset.sum_insert (by simp [s]), add_sub_right_comm, map_add]
  exact h2.trans h1

end OAI.NumberTheory.Beal.Calibration.Taper
