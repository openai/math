module

public import OAI.CategoryTheory.Langlands.Arrow
import OAI.NumberTheory.Langlands.AFExact

/-! # Kernels of arrows under exact maps -/

public noncomputable section

namespace OAI.CategoryTheory.Langlands.Arrow

open NumberTheory.Langlands

open scoped Ac

universe u
variable {C D : Ac.{u}} [Abel C] [Abel D] {F : AF C D} (h : F.Exact)

private def cmp (h : F.Exact) (X : Arrow C) :
    IsoA (F (ker X)) (ker (map F X)) :=
  (h.map_monic (inc_monic X)).iso (inc_monic _) (by
    rw [(h.map_exact (exact_inc X)).range,(exact_inc _).range]
    rfl)

private theorem cmp_inc (X : Arrow C) :
    (cmp h X).hom ≫ₐ inc _ = F.map (inc X) := Mor.Monic.iso_hom ..

def kerMap (h : F.Exact) : AI (ker.seq F) ((map F).seq ker) where
  app := cmp h
  natural f := by
    apply (inc_monic _).cancel.mp
    rw [Mor.seq_assoc, Mor.seq_assoc, cmp_inc, AF.seq_map, AF.seq_map, ker_map_inc,
      ← Mor.seq_assoc, cmp_inc, ← AF.map_seq, ker_map_inc, AF.map_seq]
    rfl

theorem kerMap_inc (X : Arrow C) :
    ((kerMap h).app X).hom ≫ₐ inc _ = F.map (inc X) := cmp_inc h X

end OAI.CategoryTheory.Langlands.Arrow
