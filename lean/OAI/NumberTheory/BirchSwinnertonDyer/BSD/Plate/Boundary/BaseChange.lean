module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CountableRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GAGAChange

/-!
# Base change and countable dimension for algebraic log forms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open BSD.Common
open scoped BSD.Common.Analytic

namespace Boundary

section
variable {R S : Type} [CommRing R] [CommRing S] [GoodBase R] [GoodBase S]
  {X : QP R} (D : Boundary X) (a : R →+* S)

theorem formsBC_QBC (ha : a.Flat) :
    (D.formsBC a).RΓ.QBC a := by
  exact (D.change_panel a ha).1

theorem formsBC_tail_QBC (ha : a.Flat) (p : ℤ) :
    ((D.formsBC a).tail p).RΓ.QBC a := by
  exact (D.change_panel a ha).2 p

end

variable {k : Type} [Field k] [GoodBase k] {X : QP k} (D : Boundary X)

theorem rank_sections_le : CountableRank k (D.forms .alg).Γ := by
  exact D.countable_sections_panel

theorem rank_forms_le : CountableRank k (D.forms .alg).RΓ.H := by
  exact D.countable_panel.1

theorem rank_forms_tail_le (p : ℤ) :
    CountableRank k ((D.forms .alg).tail p).sheaf.RΓ.H := by
  exact D.countable_panel.2 p

end Boundary
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
