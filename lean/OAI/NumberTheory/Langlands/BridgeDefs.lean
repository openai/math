module

public import OAI.NumberTheory.Langlands.Param.FiniteDefs
public import OAI.NumberTheory.Langlands.WDCentered
public import OAI.NumberTheory.Langlands.WD.ClassDefs
import OAI.NumberTheory.Langlands.FRep.NoSmall
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Comparison of parameters and Weil–Deligne pairs

For the parameter to pair map we assume W totally disconnected, which ensures
that W acts through a discrete quotient with finite image of inertia.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

namespace Param

variable [TotallyDisconnectedSpace W]

theorem openKer_rep {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
    [TotallyDisconnectedSpace W] (A : Param W) : A.rep.OpenKer := by
  have : LocallyCompactSpace W :=
    compact_ker.locallyCompactSpace_of_mem_nhds_of_group
      ((isOpen_inertia W).mem_nhds (inertia W).one_mem)
  exact A.isContinuous_rep.openKer

/-- Associated Frobenius-semisimple Weil–Deligne class. -/
def wd (P : Param (W × SU2)) : WD.Class ℂ W :=
  (WD.pi fun h : Fin P.dim =>
    WD.centered (P.multSp h).rep (P.multSp h).openKer_rep h).cl

end Param

namespace WD

/-- Parameter of a Weil–Deligne pair, using semisimplified multiplicity spaces. -/
def toParam (D : WD ℂ W) : Param (W × SU2) :=
  ∑ h ∈ Finset.range D.r.dim,
    (((D.top h).toParam (D.openKer_top h).isContinuous).twist ((h : ℂ)/2)).sp h

/-- Parameter of a Weil–Deligne class. -/
def Class.toParam (x : Class ℂ W) : Param (W × SU2) := x.out.toParam

end WD
end OAI.NumberTheory.Langlands
