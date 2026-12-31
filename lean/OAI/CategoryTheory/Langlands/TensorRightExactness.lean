module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Tensor of right exact sequences
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [SemTensor C] {A X X' B Y Y' : C}

theorem exact_desc_tensor
    (hl : ∀ V : C, (tLeft V).RightExact) (hr : ∀ V : C, (tRight V).RightExact)
    {f : Mor A X} {p : Mor X X'} {g : Mor B Y} {q : Mor Y Y'}
    (hf : ExactA f p) (hp : p.Epic) (hg : ExactA g q) (hq : q.Epic) :
    ExactA (bip.desc (f ▷ₐ Y) (X ◁ₐ g)) (p ⊗ₐ q) ∧ (p ⊗ₐ q).Epic := by
  obtain ⟨e, e'⟩ : ExactA (f ▷ₐ Y) (p ▷ₐ Y) ∧ (p ▷ₐ Y).Epic := hr Y hf hp
  obtain ⟨k, k'⟩ : ExactA (X' ◁ₐ g) (X' ◁ₐ q) ∧ (X' ◁ₐ q).Epic := hl X' hg hq
  have r : (p ▷ₐ B).Epic := (hr B hf hp).2
  rw [← wr_seq_wl p q]
  refine ⟨ExactA.iff_range.mpr ?_, e'.seq k'⟩
  rw [bip.range_desc, Mor.ker_seq, ← k.range, ← r.range_seq, wr_seq_wl, ← wl_seq_wr p g,
    Mor.range_seq, Mor.pull_push, ← e.range, sup_comm]

end OAI.CategoryTheory.Langlands
