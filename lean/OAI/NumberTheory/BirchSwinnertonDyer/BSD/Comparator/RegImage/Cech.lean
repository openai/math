module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Cech
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.CechPass.CechPass

/-!
# Pass a Ticket to a literal path Čech diagram
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
open CategoryTheory BSD.Plate BSDSpec.RegImage
open P6.PathMark Function

theorem cechPass {d : ℕ} {U : Cord meshQ} {p : U.space →ₗ[ℚ] ℚ}
    (T : Ticket U p d) (h : Surjective T.t) :
    ∃ (D : Dia (QP ℚ)) (L : Layout D) (t : (D.cordNQ 0).dual.space →ₗ[ℚ] U.space),
      PathDiagram d L.diagram ∧ (D.cordNQ 0).dual.HomQ U t ∧ Surjective t := by
  exact CechPass.cechPass T h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
