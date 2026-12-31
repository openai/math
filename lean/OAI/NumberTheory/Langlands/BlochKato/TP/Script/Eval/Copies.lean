module

public import OAI.NumberTheory.Langlands.CopyArrays
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Repeated subobjects and matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open scoped Ac
open bipro

variable {C : Ac} [Abel C] {X Y Z : C} {I J K : Type} [Finite I] [Finite J] [Finite K]

def rep (I : Type) [Finite I] (s : Sb X) : Sb (copies I X) :=
  Sb.prodPi fun _ => s

lemma mem_rep {s : Sb X} {x} :
    x ∈ rep I s ↔ ∀ i, proj (fun _ : I => X) i x ∈ s := .rfl

@[simp] lemma tuple_mem_rep {s : Sb X} {x : I → El X} :
    tuple x ∈ rep I s ↔ ∀ i, x i ∈ s :=
  Sb.tuple_mem_prodPi

@[simp] lemma rep_top : rep I (⊤ : Sb X) = ⊤ := Sb.prodPi_top _
@[simp] lemma rep_bot : rep I (⊥ : Sb X) = ⊥ := Sb.prodPi_bot _

lemma rep_mono {s t : Sb X} (h : s ≤ t) : rep I s ≤ rep I t :=
  Sb.prodPi_le_prodPi.mpr fun _ => h

lemma rep_inf (s t : Sb X) : rep I (s ⊓ t) = rep I s ⊓ rep I t := Sb.prodPi_inf ..
lemma rep_sup (s t : Sb X) : rep I (s ⊔ t) = rep I s ⊔ rep I t := Sb.prodPi_sup ..

lemma matrix_send (m : J → I → Mor X Y) {s : Sb X} {t : Sb Y}
    (h : ∀ j i, (m j i).Sends s t) :
    (matrix m).Sends (rep I s) (rep J t) := by
  apply (sends_iff_entry ..).mpr
  simpa

variable [Measured C]

lemma rk_rep (s : Sb X) : rk (rep I s) = Nat.card I * rk s := by
  let := Fintype.ofFinite I
  simp [rep, Sb.rk_eq, Length.sb_prodPi, Nat.card_eq_fintype_card]

lemma gap_rep (s t : Sb X) : gap (rep I s) (rep I t) = Nat.card I * gap s t := by
  rw [gap, ← rep_inf, rk_rep, rk_rep, gap, mul_sub]

/-- Rank of the matrix on given input, modulo given output. -/
def rate (m : J → I → Mor X Y) (s : Sb X) (t : Sb Y) : ℝ :=
  gap ((matrix m).push (rep I s)) (rep J t)

lemma rate_mono (m : J → I → Mor X Y)
    {s s' : Sb X} (h : s ≤ s') (t : Sb Y) :
    rate m s t ≤ rate m s' t :=
  gap_mono_left ((matrix m).push_mono (rep_mono h)) _

lemma rate_anti (m : J → I → Mor X Y) (s : Sb X)
    {t t' : Sb Y} (h : t ≤ t') :
    rate m s t' ≤ rate m s t :=
  gap_anti_right (rep_mono h) _

lemma rate_split (m : J → I → Mor X Y) {s : Sb X} {t t' : Sb Y} (ht : t ≤ t')
    (hm : ∀ j i, (m j i).Sends s t') :
    rate m s t + rate m ⊤ t' ≤ rate m ⊤ t := by
  unfold rate
  have inc : (matrix m).push (rep I s) ≤ rep J t' := Mor.push_le_iff.mpr (matrix_send m hm)
  have inc' := (matrix m).push_mono (rep_mono (le_top (a := s)))
  apply le_trans (add_le_add_left (gap_mono_left (le_inf inc' inc) _) _)
  rw [gap, gap, gap, inf_assoc, inf_eq_right.mpr (rep_mono ht)]
  exact le_of_eq (by abel)


end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
