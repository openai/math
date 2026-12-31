module

public import OAI.NumberTheory.Langlands.LocalGeneric
public import OAI.NumberTheory.Langlands.LocalResidue

import OAI.NumberTheory.Langlands.ResidueClosure
import OAI.NumberTheory.Langlands.GenericClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # Standalone witnesses for local model data APIs -/

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

universe u

public opaque genericKit : GenericKit.{u} := by
  exact GenericKit.proved

public opaque residueKit : ResidueKit.{u} := by
  exact ResidueKit.proved

end OAI.CategoryTheory.Langlands
