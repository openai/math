module

public import OAI.CategoryTheory.Langlands.ProlongationEmbedding
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# A countable compactness criterion ensuring finite ind-objects are actual
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Prolongation

open NumberTheory.Langlands

open scoped Ac ENNReal
variable {C : Ac.{0}} [Abel C] [Measured C]
open SeqA hiding length

/-- Bounded-size cocone principle. Arbitrarily long partial solutions suffice if targets have
bounded length and leg constraints are rank lower bounds. -/
def Cove (C : Ac.{0}) [Abel C] [Measured C] : Prop :=
  ∀ (X : ℕ → C) (s : ∀ n, Mor (X n) (X (n+1))) (r : ℕ → ℝ≥0∞) (M : ℝ),
    (∀ j, ∃ (Y : C) (f : ∀ n, Mor (X n) Y), len C Y ≤ M ∧
      (∀ n < j, s n ≫ₐ f (n+1) = f n) ∧
      (∀ n ≤ j, r n ≤ ENNReal.ofReal ((len C).rk (f n)))) →
    ∃ (Y : C) (f : ∀ n, Mor (X n) Y),
      (∀ n, s n ≫ₐ f (n+1) = f n) ∧
      (∀ n, r n ≤ ENNReal.ofReal ((len C).rk (f n)))

private theorem flood (c : Cove C) (X : SeqA C) (h : SeqA.length C X ≠ ∞) :
    ∃ (Y : C) (f : Mor X (const C Y)), ∀ n,
      live X n ≤ ENNReal.ofReal ((len C).rk ((ev n).map f)) := by
  let M := (SeqA.length C X).toReal + 1
  refine (?_ : _ → _) (c (fun n => ev n X) (step X) (live X) M ?_)
  · rintro ⟨Y,f,e,r⟩
    refine ⟨Y, shape.hom f ?_, r⟩
    intro n
    exact (Mor.seq_aid _).trans (e n).symm
  intro j
  have lt : live X j < ENNReal.ofReal M := (live_le_length ..).trans_lt (by
    exact (ENNReal.lt_ofReal_iff_toReal_lt h).mpr (lt_add_one _))
  rw [live_eq, iInf_lt_iff] at lt
  obtain ⟨k,a⟩ := lt
  let p := tr X (show j ≤ k from k.2)
  refine ⟨p.range.obj, fun n => if h : n ≤ j then tr X h ≫ₐ p.factor else 0,
    (lt_of_not_ge (fun z => (ENNReal.ofReal_le_ofReal z).not_gt a)).le, ?_, ?_⟩
  · intro n l
    dsimp only
    rw [dite_eq_left (show n+1 ≤ j from l), dite_eq_left l.le,
      ← tr_step, ← Mor.seq_assoc, tr_tr]
  · intro n l
    dsimp only
    rw [dite_eq_left l]
    apply (live_le X (l.trans k.2)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← tr_tr X l k.2]
    change (len C).rk (_ ≫ₐ p) ≤ _
    nth_rw 1 [← p.factor_incl]
    rw [← Mor.seq_assoc]
    exact (len C).rk_seq_le_left _ _

private theorem rank_le {X : SeqA C} {Y : C} (f : Mor X (const C Y)) (i : ℕ) :
    ENNReal.ofReal ((len C).rk ((ev i).map f)) ≤ (SeqA.length C).rk f := by
  refine le_trans ?_ (live_le_length f.range.obj i)
  refine le_live _ (fun j h => ENNReal.ofReal_le_ofReal ?_)
  have e : (ev i).map f = (ev i).map f.factor ≫ₐ tr f.range.obj h ≫ₐ
      (ev j).map f.range.incl := by
    erw [← natural h f.range.incl, tr_const, Mor.seq_aid, ← AF.map_seq, Mor.factor_incl]
  rw [e]
  exact ((len C).rk_seq_le_right ..).trans ((len C).rk_seq_le_left ..)

variable [Serre.Available.{0}]

private theorem monic {X Y : Prolongation C} (f : Mor X Y) (h : length C X ≠ ∞)
    (a : length C X ≤ (length C).rk f) : f.Monic := by
  apply f.exact_ker.monic_iff.mpr
  have t : (length C).sb f.ker = 0 := by
    apply (ENNReal.add_left_inj h).mp
    rw [a.antisymm ((length C).rk_le_src _), (length C).ker_add_rk, zero_add]
    exact a.antisymm ((length C).rk_le_src _)
  rw [← Mor.aid_seq f.ker.incl, faithful C _ t, Mor.zero_seq]

theorem Cove.actual [LengthComplete C] (c : Cove C) (Z : Prolongation C)
    (h : length C Z ≠ ∞) : ∃ A, Nonempty (IsoA (inc C A) Z) := by
  let X := repr Z
  change length C (Q C X) ≠ ∞ at h
  obtain ⟨Y,f,r⟩ := flood c X h
  have m : ((Q C).map f).Monic := by
    apply monic _ h
    rw [length_Q, ← (length C).precomp_rk (Q_exact C), length_eq]
    exact iSup_le fun i => (r i).trans (rank_le f i)
  obtain ⟨A,⟨e⟩⟩ := actual_of_monic (A := Y) _ m
  exact ⟨A,⟨e.symm⟩⟩

end OAI.CategoryTheory.Langlands.Prolongation
