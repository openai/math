module

public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Isomorphism on cokernels induced by a square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ExactA

variable {C : Ac} [Abel C] {A B X D E Y : C}

open scoped Ac

variable {i : Mor A B} {p : Mor B X} {j : Mor D E} {q : Mor E Y}
  (h : ExactA i p) (k : ExactA j q) (hp : p.Epic) (hq : q.Epic)
  (a : IsoA A D) (b : IsoA B E) (e : i ≫ₐ b.hom = a.hom ≫ₐ j)

include h k hp hq e

/-- Induced iso on cokernels. -/
def cokIso : IsoA X Y :=
  hp.iso (b.hom_epic.seq hq) (by
    rw [Mor.ker_seq, ← h.range, ← k.range, ← a.hom_epic.range_seq j, ← e,
      Mor.range_seq, b.hom_monic.pull_push])

theorem cokIso_hom : p ≫ₐ (h.cokIso k hp hq a b e).hom = b.hom ≫ₐ q :=
  Mor.Epic.iso_hom ..

theorem cokIso_inv : q ≫ₐ (h.cokIso k hp hq a b e).inv = b.inv ≫ₐ p := by
  apply b.hom_epic.cancel.mp
  rw [← Mor.seq_assoc, ← cokIso_hom h k hp hq a b e, Mor.seq_assoc]
  simp [← Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ExactA
