module

public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.LocalWeil.Degree

/-! Local Frobenius reads. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open WeilDegree

variable [HasLoc K]

/-- Chosen arithmetic Frobenius placement. -/
def aFrob (v : FinPlace F) : ZF K ι :=
  locFin K ι v (frob _, 1)

/-- Chosen geometric Frobenius placement. -/
def gFrob (v : FinPlace F) : ZF K ι :=
  (aFrob K ι v)⁻¹

lemma gFrob_eq (v : FinPlace F) :
    gFrob K ι v = locFin K ι v ((frob _)⁻¹, 1) := by
  rw [gFrob, aFrob, ← map_inv]
  congr 1
  exact Prod.ext rfl inv_one

variable {K ι}

/-- Geometric Frobenius eigenvalues (even at ramified places; depends on choices there). -/
def _root_.OAI.NumberTheory.Langlands.Param.gFrobRoots (P : Param (ZF K ι)) (v : FinPlace F) : Multiset ℂ :=
  P.roots (gFrob K ι v)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
