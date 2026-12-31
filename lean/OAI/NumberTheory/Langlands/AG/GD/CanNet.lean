module

public import OAI.NumberTheory.Langlands.AG.GD.Basic
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.AG.FlatDefs

/-! # Geometric hypotheses on a groupoid -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.GD

open Space

variable {k : Type} [CommRing k] {X : Space k}

/-- Atlas and flat arrows -/
structure CanNet (G : GD X) : Prop where
  atlas : ∃ A, ∃ x : X A, Flat (ofPoint x) ∧ FpqcSurj (ofPoint x)
  src : Flat G.src

/-- For finite presentation arguments -/
structure GoodNet (G : GD X) : Prop extends G.CanNet where
  qs : QuasiSeparated (toPt X)
  qc_src : QuasiCompact G.src
  qs_src : QuasiSeparated G.src

end OAI.NumberTheory.Langlands.AG.GD
