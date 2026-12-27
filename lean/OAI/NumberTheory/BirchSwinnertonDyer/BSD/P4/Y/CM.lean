module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.GeoMap.DRFormula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.CMImpl

/-!
# CM calibration: geometric endomorphism realizing i
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open scoped _root_.Matrix

theorem cm (p : Nat.Primes) :
    ∃ φ : letter.obj.GeoMap letter.obj,
      (∀ γ : ArchSector, φ.conj γ.gal = φ.matrix) ∧
      φ.matrix.castInt ℝ *ᵥ period.symm 1 = period.symm Complex.I ∧
      ∀ x : letter.dR p, ∃ y : letter.dR p, letter.tan p y = letter.tan p x ∧
        φ.DRFormula x (fun _ : Unit => iQbar) (fun _ => y) := by
  exact cm_impl p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y
