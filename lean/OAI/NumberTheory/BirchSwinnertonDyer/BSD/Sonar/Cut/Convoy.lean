module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.ComparatorAbelianIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Isogeny and Euler products
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Abelian BSD.Common

theorem euler_eq {K : Type} [Field K] [NumberField K] {A B : Points K}
    (hA : A.IsAV) (hB : B.IsAV) (e : A.Isogenous B) : A.euler = B.euler := by
  let : Places K := Places.canonical K
  change hA.av.spec.euler = hB.av.spec.euler
  rw [AV.spec_euler, AV.spec_euler]
  have j := (Points.spec_isogenous_iff hA.av.toGS hB.av.toGS).mp e
  rw [j.euler_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
