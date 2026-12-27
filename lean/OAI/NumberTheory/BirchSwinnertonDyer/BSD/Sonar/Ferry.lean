module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.EulerAV
import OAI.NumberTheory.BirchSwinnertonDyer.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Box

/-!
# Marks do not change on Weil restriction
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar

variable {K : Type} [Field K] [NumberField K] {A : Points K}
variable {m : ℂ → ℝ}

open Common in
theorem restriction_L (hA : A.IsAV) (s : ℂ) (hs : 3/2 < s.re) :
    (A.res ℚ).euler.L s = A.euler.L s := by
  let : Places K := Places.canonical K
  let X := hA.av.res ℚ
  have hr : X.spec = A.res ℚ := hA.av.spec_res ℚ
  rw [← hr]
  exact (X.spec_isAV.isEuler.L_eq X s).trans
    ((hA.av.res_L ℚ hs).trans (hA.isEuler.L_eq hA.av s).symm)

theorem res_marks (hA : A.IsAV) : Marks A.euler m ↔ Marks (A.res ℚ).euler m :=
  ⟨Cut.marks_of_same (restriction_L hA),
    Cut.marks_of_same (fun _ hs => (restriction_L hA _ hs).symm)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
