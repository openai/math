module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Plus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix Module

namespace BSD.Common

namespace GS

variable (Y : GS ℚ) [Y.IsSemiAV]

private theorem ofBetti_mem_plus (x : Y.betti) :
    Y.ofBetti x ∈ Y.cof.plus ↔ Y.bettiConj x = x := by
  rw [P4.Coeff.mem_plus, Y.emptyMotive.conj_fix_iff, ← Subtype.coe_inj]
  rw [show Y.emptyMotive.perZ _ = x from Y.perZ_ofBetti x]
  rfl

private def iter : Y.realLattice →ₗ[ℤ] Y.cof.plus :=
  (Y.ofBetti.toLinearMap.comp Y.realToBetti).codRestrict _ (fun x =>
    (ofBetti_mem_plus Y _).mpr (Y.bettiConj_realToBetti x))

def realPlus : Y.realLattice ≃ₗ[ℤ] Y.cof.plus :=
  LinearEquiv.ofBijective (iter Y) (by
    constructor
    · exact fun _ _ h =>
        Y.realToBetti_injective (Y.ofBetti.injective (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      obtain ⟨y,rfl⟩ := Y.ofBetti.surjective x
      obtain ⟨z,rfl⟩ := (Y.mem_range_realToBetti y).mpr ((ofBetti_mem_plus Y _).mp hx)
      exact ⟨z,rfl⟩)

theorem perZ_realPlus (x : Y.realLattice) :
    Y.perZ (Y.realPlus x).val = Y.lieExtendOver ℝ ℂ x :=
  Y.perZ_ofBetti _

end GS

namespace AV
variable (A : AV ℚ) [A.BlochSetup]

/-- Chosen plus basis. -/
def basisPlus : Basis (Fin A.dim) ℤ A.G.cof.plus :=
  A.realBasisG.map A.G.realPlus

theorem perZ_basisPlus (i : Fin A.dim) :
    A.G.perZ (A.basisPlus i).val = A.G.lieExtendOver ℝ ℂ (A.realBasisG i) := by
  rw [basisPlus, Basis.map_apply, GS.perZ_realPlus]

theorem mark_log_basisPlus (i : Fin A.dim) (j : Shape.one) :
    (A.mark (.inl i)).log j = A.G.perZ (A.basisPlus i).val := by
  rw [perZ_basisPlus, mark_log, markLog_inl]

/-- Index for the Betti lift. -/
abbrev markIdx (i : A.MarkIdx) : (A.mark i).shape :=
  (A.mark i).right ()

theorem mark_conj (i : A.MarkIdx) :
    (A.mark i).cof.conj *ᵥ Pi.single (A.markIdx i) 1 =
    Pi.single (A.markIdx i) 1 := by
  apply OneMotive.conj_single
  rw [mark_log, GS.conj_lieExtend_real]

theorem mark_diff_inl (p : Nat.Primes) (i : Fin A.dim) (σ : GalAbs ℚ) :
    (A.mark (.inl i)).diff p (Pi.single (A.markIdx (.inl i)) 1) σ =
      A.G.cof.act p σ *ᵥ A.G.cof.inc ℤ_[p] (A.basisPlus i).val -
      A.G.cof.inc ℤ_[p] (A.basisPlus i).val :=
  (A.mark (.inl i)).diff_single_of_log p (A.mark_log_basisPlus i _) σ

end AV

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
