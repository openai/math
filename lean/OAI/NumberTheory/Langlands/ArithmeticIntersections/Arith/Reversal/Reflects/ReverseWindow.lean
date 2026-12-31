module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalWindowCut

/-!
# Reversing a window arrow
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac
open Arith

variable {R : Arith}

noncomputable section

variable {S : Arith} {v : R.Place} {w : S.Place} {r : Reversal R S}
  (h : r.Reflects v w) {a b c d : ℝ} (had : a + d = 0) (hbc : b + c = 0)
  (A B C : R.Bundle)

variable (f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj))

def windowMap : Mor (w.reduce c d (r.bundle B).obj) (w.reduce c d (r.bundle A).obj) :=
  (h.reduceIso had hbc B).hom ≫ₐ r.tmap f ≫ₐ (h.reduceIso had hbc A).inv

theorem windowMap_hom :
    h.windowMap had hbc A B f ≫ₐ (h.reduceIso had hbc A).hom =
    (h.reduceIso had hbc B).hom ≫ₐ r.tmap f := by
  simp [windowMap, Mor.seq_assoc]

theorem windowMap_map (g : Mor A.obj B.obj) :
    h.windowMap had hbc A B ((v.reduce a b).map g) = (w.reduce c d).map (r.map A B g) := by
  apply (h.reduceIso had hbc A).hom_monic.cancel.mp
  rw [windowMap_hom, reduceIso_nat]

theorem windowMap_seq (g : Mor (v.reduce a b B.obj) (v.reduce a b C.obj)) :
    h.windowMap had hbc A C (f ≫ₐ g) =
      h.windowMap had hbc B C g ≫ₐ h.windowMap had hbc A B f := by
  simp [windowMap, tmap_seq, Mor.seq_assoc]

@[simp]
theorem windowMap_zero : h.windowMap had hbc A B 0 = 0 := by
  simp [windowMap]

theorem windowMap_epic (hf : f.Monic) : (h.windowMap had hbc A B f).Epic :=
  (h.reduceIso had hbc B).hom_epic.seq
    ((r.epic_tmap.mpr hf).seq (h.reduceIso had hbc A).inv_epic)

theorem windowMap_isIso (hf : f.IsIso) : (h.windowMap had hbc A B f).IsIso :=
  (h.reduceIso had hbc B).hom_isIso.seq
    ((r.tmap_isIso hf).seq (h.reduceIso had hbc A).inv_isIso)

theorem windowMap_pull (U : Sb (v.reduce a b A.obj)) :
    (h.windowMap had hbc A B f).pull (h.windowCut had hbc A U) =
      h.windowCut had hbc B (f.push U) :=
  (r.pull_torCut_push _ _ _ _ (h.windowMap_hom had hbc A B f) U).symm

theorem windowMap_push (U : Sb (v.reduce a b B.obj)) :
    (h.windowMap had hbc A B f).push (h.windowCut had hbc B U) =
      h.windowCut had hbc A (f.pull U) :=
  (r.pull_torCut_pull _ _ _ _ (h.windowMap_hom had hbc A B f) U).symm

theorem windowMap_ker :
    (h.windowMap had hbc A B f).ker = h.windowCut had hbc B f.range := by
  rw [← Mor.push_top, ← windowMap_pull, windowCut_top, Mor.pull_bot]

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
