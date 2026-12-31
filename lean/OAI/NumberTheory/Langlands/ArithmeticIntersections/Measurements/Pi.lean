module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record

/-!
# Dependent products of probes, states and records
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {D : ProbeData} {I L M : Type} [Finite L] [Finite M]
variable {X : I → Type} [∀ i, Finite (X i)]

namespace Probe

lemma pull_prod {ι : Type*} (f : L → M) (s : Finset ι) (x : ι → Probe D M) :
    pull f (∏ i ∈ s, x i) = ∏ i ∈ s, pull f (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih => simp [h, ih]

lemma price_pi [Fintype I] (x : ∀ i, Probe D (X i)) :
    (∏ i, pull (fun w : ∀ j, X j => w i) (x i)).price = ∑ i, (x i).price := by
  classical
  induction hn : Fintype.card I using Nat.strongRecOn generalizing I with
  | ind _ ih =>
    rcases isEmpty_or_nonempty I with _|h
    · let e : (∀ j, X j) ≃ Unit :=
        ⟨fun _ => (), fun _ j => isEmptyElim j,
          fun _ => funext fun j => isEmptyElim j, fun _ => rfl⟩
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
      rw [← pull_one e, price_pull_equiv, price_unit_one]
    · obtain ⟨i⟩ := h
      let J := {j // j ≠ i}
      have h : Fintype.card J < _ :=
        (Fintype.card_subtype_lt (x := i) (by simp)).trans_eq hn
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
        Fintype.sum_eq_add_sum_subtype_ne _ i, ← ih _ h (X := fun j : J => X j) (fun j => x j) rfl,
        ← price_prod, ← price_pull_equiv (Equiv.piSplitAt i X)]
      simp only [pull_mul, pull_prod, ← pull_comp]
      rfl

end Probe

namespace State

lemma val_finset {ι : Type*} (x : ι → State D L) (s : Finset ι) :
    (s.sup x).val = ∏ i ∈ s, (x i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih => simp [h, ih]

lemma val_iSup_prod {ι : Type*} [Fintype ι] (x : ι → State D L) :
    (⨆ i, x i).val = ∏ i, (x i).val := by
  rw [← val_finset]
  congr 1
  exact le_antisymm (iSup_le fun i => Finset.le_sup (Finset.mem_univ i))
    (Finset.sup_le fun i _ => le_iSup x i)

lemma price_pi [Fintype I] (x : ∀ i, State D (X i)) :
    (⨆ i, pull (fun w : ∀ j, X j => w i) (x i)).val.price = ∑ i, (x i).val.price := by
  simp only [val_iSup_prod, val_pull, Probe.price_pi]

end State

namespace Scene
open scoped Ac
variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type} [Zero H]
variable (p : Scene C H good) (z : H × ℝ)

lemma score_pi [Fintype I] (x : ∀ i, L → X i) (s : ∀ i, X i → ℝ) :
    p.score z (fun l i => x i l) (fun w => ∑ i, s i (w i)) = ∏ i, p.score z (x i) (s i) := by
  classical
  induction hn : Fintype.card I using Nat.strongRecOn generalizing I with
  | ind _ ih =>
    rcases isEmpty_or_nonempty I with _|h
    · have he : (fun l i => x i l) = (fun _ i => isEmptyElim i) :=
        funext fun _ => funext fun i => isEmptyElim i
      rw [he, score_const]
      simp
    · obtain ⟨i⟩ := h
      let J := {j // j ≠ i}
      have h : Fintype.card J < _ :=
        (Fintype.card_subtype_lt (x := i) (by simp)).trans_eq hn
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
        ← ih _ h (X := fun j : J => X j) (fun j => x j) (fun j => s j) rfl, score_mul]
      exact p.score_eq (fun _ _ => (Equiv.piSplitAt i X).injective.eq_iff.symm)
        (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i)

lemma record_pi [Finite I] (x : ∀ i, L → X i) :
    p.record z (fun l i => x i l) = ⨆ i, p.record z (x i) := by
  let := Fintype.ofFinite I
  apply State.ext
  simp only [State.val_iSup_prod, val_record]
  rw [← score_pi]
  simp; rfl

lemma record_pi_id [Finite I] (Y : I → Type) [∀ i, Finite (Y i)] :
    (p.record z id : State p.data (∀ i, Y i)) = ⨆ i, p.record z (fun w => w i) :=
  p.record_pi z (fun i (w : ∀ j, Y j) => w i)

end Scene

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
