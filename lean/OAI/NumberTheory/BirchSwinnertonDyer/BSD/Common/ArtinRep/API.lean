module

public import OAI.NumberTheory.BirchSwinnertonDyer.ArtinCoind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.ArtinConductor
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.CoindCharacter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Cyclic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArtinGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Brauer

/-!
# Decomposition and induction formulas for Artin representations
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep

variable (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]

section Extension

variable [Algebra K F]

/-- Induced trivial representation inflated from the regular representation. -/
theorem regular [IsGalois K F] :
    Combo ((triv F).coind K)
      (fun r : Irr Gal(F/K) => r.artin) (fun r => (r.d : ℤ)) := by
  exact regular_aux K F

variable {F}

theorem Combo.coind {A : ArtinRep F} {ι : Type} [Fintype ι] {B : ι → ArtinRep F} {c : ι → ℤ}
    (h : Combo A B c) :
    Combo (A.coind K) (fun i => (B i).coind K) c := by
  exact h.coind_aux K

theorem Conj.coind {A B : ArtinRep F} (h : Conj A B) : Conj (A.coind K) (B.coind K) := by
  exact h.coind_aux K

end Extension

theorem character_coind_self (A : ArtinRep K) (g : GalAbs K) :
    (A.coind K).character g = A.character g := by
  exact congrFun (Representation.char_iso (A.coind_self_equiv K).some) g

/-- Brauer induction. -/
theorem brauer (A : ArtinRep ℚ) :
    ∃ (n : ℕ) (B : Fin n → ArtinTerm) (c : Fin n → ℤ), (∀ i, (B i).A.dim = 1) ∧
      Combo A (fun i => (B i).A.coind ℚ) c := by
  exact brauer_aux A

variable {F}

/-- A degree one character occurs in an abelian factorization (we only state
the induced character formula here). -/
theorem cyclic (A : ArtinRep F) (h : A.dim = 1) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Places E)
      (n : ℕ) (B : Fin n → ArtinRep F),
      (∀ i, (B i).dim = 1) ∧ (∃ i, B i = A) ∧
      Combo ((triv E).coind ℚ) (fun i => (B i).coind ℚ) (fun _ => 1) := by
  exact A.cyclic_aux h

/-- Induction formula for conductors. -/
theorem logConductor_coind [Places F] (A : ArtinRep F) :
    (A.coind ℚ).logConductor =
      A.dim * Real.log |(NumberField.discr F : ℝ)| + A.logConductor := by
  exact A.logConductor_coind'

variable (F)

theorem logConductor_coind_triv :
    ((triv F).coind ℚ).logConductor = Real.log |(NumberField.discr F : ℝ)| := by
  exact logConductor_coind_triv'

/-- Conductor-discriminant formula. -/
theorem sum_logConductor [IsGalois ℚ F] :
    ∑ r : Irr Gal(F/ℚ), r.d * r.artin.logConductor = Real.log |(NumberField.discr F : ℝ)| := by
  rw [← logConductor_coind_triv, (regular ℚ F).logConductor]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep
