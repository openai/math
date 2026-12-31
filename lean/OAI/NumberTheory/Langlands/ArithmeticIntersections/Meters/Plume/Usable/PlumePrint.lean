module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Plume.PlumeCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Plume.PlumeLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Plume.PlumeTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Crew

/-!
# Input and output print for a finite generic flag
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Decks
open scoped Ac

namespace Plume.Usable

variable {R : Arith} [LengthComplete R.G] {A : R.Bundle} {f : Plume A.Cut}
variable (h : f.Usable A)

abbrev inks : Inks A where
  I := f.I
  P i := (h.ge i).subbundle
  score := f.level
  good := h.high
  leg i := inc (h.ge i)

abbrev dyes : Dyes A where
  I := f.I
  P i := (h.gt i).quotBundle
  score := f.level
  good := h.low
  leg i := drop (h.gt i)

variable {v : R.Place} (σ : Specialization v) [σ.Good]

theorem print_in : h.inks.Print 1 (f.join σ A) := by
  obtain ⟨j, hj⟩ := inc_split (h.ge 0) f.ge_zero
  change j ≫ₐ h.inks.leg 0 = _ at hj
  have read {X : R.G} (g : Mor (R.gen A.inB) X) :
      R.gen.map j ≫ₐ R.gen.map (h.inks.leg 0) ≫ₐ g = g := by
    rw [← Mor.seq_assoc, ← AF.map_seq, hj]
    simp
  constructor
  · intro X g hg
    rw [← read g, hg, Mor.seq_zero]
  · intro X N g
    rw [join, sup_test]
    simp only [Finset.mem_univ, forall_const, one_mul]
    have test (i) := test_ge (h.ge i) σ (f.first i) N g
    refine ⟨fun u i => ((test i).mp (u i)).2, fun u i => (test i).mpr ⟨?_, u i⟩⟩
    rw [← read g]
    exact ((sheet_gen j).shift v le_rfl).seq (u 0)

theorem print_out : h.dyes.Print 1 (f.meet σ A) := by
  obtain ⟨j, hj⟩ := drop_split (h.gt f.last) f.gt_last
  change h.dyes.leg f.last ≫ₐ j = _ at hj
  have read {X : R.G} (g : Mor X (R.gen A.inB)) :
      (g ≫ₐ R.gen.map (h.dyes.leg f.last)) ≫ₐ R.gen.map j = g := by
    rw [Mor.seq_assoc, ← AF.map_seq, hj]
    simp
  constructor
  · intro X g hg
    rw [← read g, hg, Mor.zero_seq]
  · intro X N g
    rw [meet, inf_test]
    simp only [Finset.mem_univ, forall_const, one_mul]
    have test (i) := test_gt (h.gt i) σ (f.final i) N g
    refine ⟨fun u i => ((test i).mp (u i)).2, fun u i => (test i).mpr ⟨?_, u i⟩⟩
    rw [← read g]
    exact (u f.last).seq ((sheet_gen j).shift v le_rfl)

end Plume.Usable
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
