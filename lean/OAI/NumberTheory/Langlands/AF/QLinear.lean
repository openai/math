module

public import OAI.NumberTheory.Langlands.AF.ResolveDefs
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.SbFactor

/-! # Rational linearity via covers -/

public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} [Abel D]

theorem qLinear_of_cover (i : AF C D)
    (h : ∀ Y : D, ∃ (X : C) (f : Mor (i X) Y), f.Epic)
    [QLinear C] : QLinear D where
  isIso_nsmul_aid Y n hn := by
    have nat {X Y : D} (f : Mor X Y) :
        (n • aid X) ≫ₐ f = f ≫ₐ (n • aid Y) := by
      exact (map_nsmul (Mor.postHom f) n (aid X)).trans
        (by simpa [Mor.postHom, Mor.preHom] using (map_nsmul (Mor.preHom f) n (aid Y)).symm)
    have epi (Y : D) : (n • aid Y).Epic := by
      obtain ⟨X, f, hf⟩ := h Y
      have e := (i.map_isIso (QLinear.isIso_nsmul_aid X n hn)).epic.seq hf
      have m : i.map (n • aid X) = n • i.map (aid X) :=
        map_nsmul (i.mapHom _ _) _ _
      rw [m, map_aid, nat] at e
      exact e.of_seq
    refine Mor.isIso_iff.mpr ⟨(n • aid Y).exact_ker.monic_iff.mpr ?_, epi Y⟩
    apply (epi _).cancel.mp
    rw [nat, Mor.ker_incl_seq, Mor.seq_zero]

theorem Resolves.qLinear {i : AF C D} (hi : i.Resolves) [QLinear C] : QLinear D :=
  i.qLinear_of_cover hi.cover

end OAI.NumberTheory.Langlands.AF
