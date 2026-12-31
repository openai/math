module

public import OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws
public import OAI.NumberTheory.Langlands.BlochKato.CoreAPI
public import OAI.NumberTheory.Langlands.BlochKato.Radar.AnchorLaws.AnchorAPI
public import OAI.NumberTheory.Langlands.BlochKato.EnergyAPI

/-!
# Radar validity

Composition of APIs of Paper 9 X1–6.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Radar

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

/-- Main transverse laws. -/
structure Valid (R : Radar F) : Prop extends
  R.JetLaws, R.Core, R.AnchorLaws, R.EnergyLaws

end OAI.NumberTheory.Langlands.BlochKato.Radar
