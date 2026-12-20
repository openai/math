module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Model
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.CoordMake
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TanBasisLift
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.UVDim
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.DagFree
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Noetherian
/-!
# Adapted tangent bases on a lifting model
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k]
  {π : R →+* k} {A : AGp (Sp k)} {U : A.UVE}

lemma Coord.exists_of_ffree [Nontrivial k] (h : Lift.FFree k) (U : A.UVE) :
    Nonempty (Coord U) := by
  have := U.abVar.smooth
  have := h (A.Tan (Sp.pt (.id k)))
  obtain ⟨P,hP⟩ := Ideal.exists_maximal k
  let q := Ideal.Quotient.mk P
  let := Ideal.Quotient.field P
  obtain ⟨b⟩ := A.exists_tanBasis_of_finrank q U.n
    (by rw [← (A.lieTan _).finrank_eq, U.lie_finrank])
  obtain ⟨c,-⟩ := Coord.exists_of_aBasis (U := U) b
  exact ⟨c⟩

namespace Model

variable (m : Model p π U)
include m

lemma ffree : Lift.FFree R := by
  have := m.dagFinite.noetherian
  have := m.domain
  have := m.principal
  exact Lift.dagFree m.wc m.regular m.reduction

lemma exists_coord : Nonempty (Coord U) := by
  have := m.domain
  have := m.principal
  exact Coord.exists_of_ffree (Lift.FFree.pid k) _

lemma exists_coordB : Nonempty (Coord m.UB) := by
  have := m.domain
  have := π.domain_nontrivial
  exact Coord.exists_of_ffree m.ffree _

end Model
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
