module

public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Arrows exact -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.DMap

open CategoryTheory

theorem exact {A B : DGCat.{0}} [Stable A] [Stable B] (F : A ⟶ B) : Exact F.h :=
  F.rep.exact

end OAI.NumberTheory.Langlands.DG.DMap
