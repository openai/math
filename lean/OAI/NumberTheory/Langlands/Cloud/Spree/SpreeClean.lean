module

public import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tests on pairs for through specializations

`Clean p q` if this pair suffers no gap loss. Printing and covering
arrows are detected entirely by such tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud.Spree

open scoped Ac

open Wires

variable {A B : Cloud} {F : AF A.N B.N} (s : A.Spree B F)
variable {c d : ℝ} {X Y Z : A.N}
variable {f f' : Mor (A.W.eval d X) (A.W.eval d Y)}
variable {g g' : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))}

lemma prodSb (p : Sb (A.W.eval d X)) (q : Sb (A.W.eval d Y)) :
    s.sp ((A.W.eval d).prodSb p q) =
      (F.seq (B.W.eval d)).prodSb (s.sp p) (s.sp q) :=
  (s.obs d).sp_prod p q

variable (p q : Sb (A.W.eval d X))

/-- No gap loss for this pair. -/
def Clean : Prop := s.sp (p ⊓ q) = s.sp p ⊓ s.sp q

lemma sp_inf_le : s.sp (p ⊓ q) ≤ s.sp p ⊓ s.sp q :=
  le_inf (s.mono inf_le_left) (s.mono inf_le_right)

lemma le_sp_sup : s.sp p ⊔ s.sp q ≤ s.sp (p ⊔ q) :=
  sup_le (s.mono le_sup_left) (s.mono le_sup_right)

variable {s p q}

lemma Clean.sup (h : s.Clean p q) : s.sp (p ⊔ q) = s.sp p ⊔ s.sp q := by
  symm
  apply (len_faithful B.C).sb_eq (s.le_sp_sup p q)
  refine add_right_cancel (b := (len B.C).sb (s.sp p ⊓ s.sp q)) ?_
  rw [Length.modular, ← h, len_sp, len_sp, len_sp, len_sp,
    ← mul_add, ← mul_add, Length.modular]

lemma print_iff_clean : s.Print d f ↔
    s.Clean ((A.W.eval d).graphSb f) ((A.W.eval d).prodSb ⊥ ⊤) := by
  constructor
  · rintro ⟨g, h⟩
    rw [Clean, AF.graphSb_inf, sp_bot, h, prodSb, sp_bot, sp_top, AF.graphSb_inf]
  · intro h
    have h' := h.sup
    rw [Clean, AF.graphSb_inf, sp_bot, prodSb, sp_bot, sp_top] at h
    rw [AF.graphSb_sup, sp_top, prodSb, sp_bot, sp_top] at h'
    obtain ⟨g, hg⟩ := (F.seq (B.W.eval d)).of_complement _ h.symm h'.symm
    exact ⟨_, hg.symm⟩

private lemma hor {C D : Ac} [Abel D] (F : AF C D) {X Y : C} (f : Mor (F X) (F Y)) :
    F.graphSb f ⊓ F.prodSb ⊤ ⊥ = F.prodSb f.ker ⊥ := by
  ext
  rw [Sb.mem_inf, AF.mem_graphSb, AF.mem_prodSb, AF.mem_prodSb, Sb.mem_bot, Mor.mem_ker,
    and_iff_right (Sb.mem_top _)]
  exact and_congr_left fun h => by rw [h]

lemma covers_iff_clean : s.Covers d f ↔
    s.Print d f ∧ s.Clean ((A.W.eval d).graphSb f) ((A.W.eval d).prodSb ⊤ ⊥) := by
  by_cases hp : s.Print d f
  · obtain ⟨g, h⟩ := hp
    rw [h.covers_iff_ker, and_iff_right h.print, Clean, hor, prodSb, h, prodSb,
      sp_bot, sp_top, hor, AF.prodSb_inj, and_iff_left rfl]
    exact eq_comm
  · exact iff_of_false (fun h => hp h.print) (fun h => hp h.1)

end OAI.NumberTheory.Langlands.Cloud.Spree
