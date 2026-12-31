module

public import OAI.NumberTheory.Langlands.LatticeModifications.BenchDefs
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Active insertion at right. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open CategoryTheory.Langlands

open LatticeModifications

open scoped Ac

variable (B : Bench) {E D : B.N}

def plug (X : B.N) (p : B.Arr (tUnit _) E) : B.Arr X (X ⊗ₒ E) :=
  B.F.map (tRUnit X).inv ≫ₐ B.A.wl X p

variable (X Y : B.N)

private theorem swap (p : B.Arr D E) :
    B.A.wl (X ⊗ₒ Y) p ≫ₐ B.F.map (tSwapRight X Y E).hom =
    B.F.map (tSwapRight X Y D).hom ≫ₐ B.A.wr (B.A.wl X p) Y := by
  simp only [tSwapRight_hom, AF.map_seq, Mor.seq_assoc]
  rw [← Mor.seq_assoc, Active.wl_natural, Mor.seq_assoc,
    ← Mor.seq_assoc (B.A.wl _ _), Active.wl_assoc, Mor.seq_assoc, Active.wl_braid]

variable (p : B.Arr (tUnit _) E)

theorem plug_nat (f : Mor X Y) :
    B.F.map f ≫ₐ plug B Y p = plug B X p ≫ₐ B.F.map (f ▷ₐ E) := by
  rw [plug, plug, ← Mor.seq_assoc, ← AF.map_seq, tRUnit_inv_nat, AF.map_seq]
  simp only [Mor.seq_assoc, Active.wl_natural]

private theorem step :
    (tRUnit (X ⊗ₒ Y)).inv ≫ₐ (tSwapRight X Y (tUnit _)).hom = (tRUnit X).inv ▷ₐ Y := by
  rw [← Mor.aid_seq ((tRUnit X).inv ▷ₐ Y), ← (tRUnit (X ⊗ₒ Y)).inv_hom,
    ← tSwapRight_unit, Mor.seq_assoc, Mor.seq_assoc]
  simp [← tMap_seq]

theorem plug_swap :
    plug B (X ⊗ₒ Y) p ≫ₐ B.F.map (tSwapRight X Y E).hom = B.A.wr (plug B X p) Y := by
  rw [plug, plug, Mor.seq_assoc, swap, Active.wr_seq, Active.wr_passive,
    ← Mor.seq_assoc, ← AF.map_seq, step]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
