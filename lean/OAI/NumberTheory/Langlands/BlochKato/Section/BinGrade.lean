module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Framer

/-!
# Binary coefficient grading

Paper 9 sw:D2. The operation on F is length-preserving for *any*
Gap between comparable inputs and nonexpansive on all pairs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace BinGrade

variable {L : Type*} [CompleteLattice L] [IsModularLattice L]
variable (P Q : L)

/-- Grade high at P, low at complementary Q. -/
def op (x) := x ⊓ P ⊔ (x ⊔ P) ⊓ Q

omit [IsModularLattice L] in
lemma mono : Monotone (op P Q) := fun _ _ h =>
  sup_le_sup (inf_le_inf h le_rfl) (inf_le_inf (sup_le_sup h le_rfl) le_rfl)

variable {P Q} (d : IsCompl P Q) {x y R : L}

include d

lemma inf_high (x) : op P Q x ⊓ P = x ⊓ P := by
  rw [op, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, d.symm.inf_eq_bot]
  simp

lemma sup_high (x) : op P Q x ⊔ P = x ⊔ P := by
  rw [op, sup_assoc, inf_sup_assoc_of_le _ le_sup_right, d.symm.sup_eq_top]
  simp

omit [IsModularLattice L] d in
lemma gap_le (g : Gap L) (x y) : g (op P Q x) (op P Q y) ≤ g x y := by
  apply (g.sup_cross ..).trans
  rw [add_comm]
  exact (add_le_add (g.inf_diag_le ..) le_rfl).trans (g.diag ..)

lemma gap_eq (g : Gap L) (h : y ≤ x) : g (op P Q x) (op P Q y) = g x y := by
  rw [← g.diag_eq (mono P Q h) P]
  simp only [inf_high d, sup_high d]
  exact g.diag_eq h P

lemma fix (h : (x ⊔ P) ⊓ Q ≤ x) : op P Q x = x := by
  have hx : op P Q x ≤ x := sup_le inf_le_left h
  have hh := sup_inf_assoc_of_le P hx
  rw [sup_high d, inf_eq_right.mpr le_sup_left, inf_comm P, ← inf_high d x,
    sup_eq_left.mpr inf_le_left] at hh
  exact hh.symm

lemma of_low (h : x ≤ P) : op P Q x = x :=
  fix d (by rw [sup_eq_right.mpr h,d.inf_eq_bot]; exact bot_le)

lemma of_high (h : P ≤ x) : op P Q x = x :=
  fix d (by rw [sup_eq_left.mpr h]; exact inf_le_left)

lemma inf_mono (x) (h : R ≤ P ∨ P ≤ R) : op P Q (x ⊓ R) = op P Q x ⊓ R := by
  rcases h with h|h
  · rw [of_low d (inf_le_right.trans h)]
    calc
      _ = (x ⊓ P) ⊓ R := by rw [inf_assoc, inf_eq_right.mpr h]
      _ = _ := by rw [← inf_high d x, inf_assoc, inf_eq_right.mpr h]
  · rw [op, op, sup_inf_assoc_of_le _ (inf_le_right.trans h)]
    rw [inf_assoc, inf_eq_right.mpr h, inf_comm x R, inf_sup_assoc_of_le _ h]
    ac_rfl

end BinGrade

namespace Framer
open BinGrade

variable {D : DivSys} {F : Fam D} {ι : Type} (A : Framer F ι)


variable (s : Set ι)

/-- Raw grading, without boundary saturation. -/
def bin : F → F := op (A s) (A sᶜ)

lemma parts : IsCompl (A s) (A sᶜ) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  simp [← A.toCellFrame.union, ← A.toCellFrame.inter]

lemma bin_mono : Monotone (A.bin s) := mono _ _

lemma cut_bin (p x) : F.cut p (A.bin s x) = A.bin s (F.cut p x) := by
  simp only [bin, op, OrderIso.map_sup, OrderIso.map_inf, A.cut]

variable [Finite ι]
lemma bin_fixed {x} (h : A.Framed x) : A.bin s x = x := by

  apply fix (A.parts s)
  apply A.le_of_proj
  intro i
  by_cases hi : i ∈ s
  · rw [A.proj_zero]; exact bot_le
    refine inf_le_right.trans (A.toCellFrame.mono ?_)
    exact fun _ hj => ne_of_mem_of_not_mem hj (Set.notMem_compl_iff.mpr hi)
  apply (A.proj_mono i inf_le_left).trans
  rw [A.proj_sup, A.proj_zero (x := A s), sup_bot_eq]; exact h.bound i
  exact A.toCellFrame.mono (fun _ hj => ne_of_mem_of_not_mem hj hi)

@[simp] lemma bin_here (d) : A.bin s (F.scalar d) = F.scalar d :=
  A.bin_fixed s (A.scalar d)

/-- Divide a model by one coefficient bin. -/
def grade (M : F.Model) : F.Model :=
  .of (A.bin s M.val)
    (by obtain ⟨p,h⟩ := M.small; exact ⟨p, by simpa using A.bin_mono s h⟩)
    (by obtain ⟨p,h⟩ := M.large; exact ⟨p, by simpa using A.bin_mono s h⟩)

lemma val_grade (M) : (A.grade s M).val = F.bd (A.bin s M.val) := rfl

lemma grade_mono : Monotone (A.grade s) :=
  fun _ _ h => F.bd.monotone (A.bin_mono s h)

lemma grade_fixed {M} (h : A.Splits M) : A.grade s M = M := by
  apply Fam.Model.ext
  rw [val_grade, A.bin_fixed s h, M.closed]

section
open Fam Model

variable (T : F.HasTwists)

include T

omit [Finite ι] in
private lemma cut_le {d : D.carrier} (M : F.Model) (p : D.pr) (h : (p : D) ≤ d) :
    F.cut (-p) M.val ≤ (twist d M).val := by
  rw [F.twist_correct T, Fam.turn_def]
  apply le_trans _ (F.le_bd _)
  exact le_iSup₂_of_le p h le_rfl

private lemma twist_le_grade (d) (M) :
    twist d (A.grade s M) ≤ A.grade s (twist d M) := by
  let N := A.grade s (twist d M)
  change (twist d (A.grade s M)).val ≤ N.val
  rw [F.twist_correct T, Fam.turn_def, bd_le_iff]
  refine iSup_le fun p => iSup_le fun h => (cut_le T _ p le_rfl).trans ?_
  suffices A.grade s M ≤ twist (-(p:D)) N from twist_le_iff.mpr this
  rw [le_def, val_grade, bd_le_iff]
  apply le_trans _ (cut_le T N (-p) le_rfl)
  rw [neg_neg, ← neg_neg p, ← cut_le_iff, cut_bin]
  exact (A.bin_mono s (cut_le T M p h)).trans (F.le_bd _)

lemma grade_twist (d) (M) : A.grade s (twist d M) = twist d (A.grade s M) := by
  apply le_antisymm _ (A.twist_le_grade s T d M)
  rw [le_twist_iff]
  simpa [← twist_add] using A.twist_le_grade s T (-d) (twist d M)

lemma grade_leOff {M N d} (h : LeOff d M N) : LeOff d (A.grade s M) (A.grade s N) := by
  obtain ⟨t,b,c⟩ := h
  exact ⟨t,b,(A.grade_mono s c).trans_eq (A.grade_twist s T _ _)⟩

lemma grade_near {M N d} (h : Near d M N) : Near d (A.grade s M) (A.grade s N) :=
  ⟨A.grade_leOff s T h.1, A.grade_leOff s T h.2⟩

end

lemma ell_grade (w) (M : F.Model) :
    F.ell w M.val ⊥ ≤ F.ell w (A.grade s M).val ⊥ := by
  have e := gap_eq (A.parts s) (F.ell w) (bot_le (a := M.val))
  rw [of_low (A.parts s) bot_le] at e
  rw [← e]
  exact (F.ell w).mono_left (F.le_bd _)

lemma beta_bd_twice (F : Fam D) (i x y) :
    F.beta i (F.bd x) (F.bd y) = F.beta i x y :=
  let h t := (F.beta i).zero (F.le_bd t)
  ((F.beta i).congr_left (F.beta_bd i x) (h x)).trans
    ((F.beta i).congr_right (F.beta_bd i y) (h y))

lemma beta_grade (i) (M N : F.Model) :
    F.beta i (A.grade s M).val (A.grade s N).val ≤ F.beta i M.val N.val := by
  rw [val_grade,val_grade,beta_bd_twice]
  exact gap_le ..

lemma beta_grade_eq (i) {M N : F.Model} (h : N ≤ M) :
    F.beta i (A.grade s M).val (A.grade s N).val = F.beta i M.val N.val := by
  rw [val_grade,val_grade,beta_bd_twice]
  exact gap_eq (A.parts s) _ h

end Framer
end OAI.NumberTheory.Langlands.BlochKato.Section
