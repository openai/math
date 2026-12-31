module

public import OAI.NumberTheory.Langlands.BlochKato.EnergyAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact
public import OAI.NumberTheory.Langlands.BlochKato.Section.ExternalFrame

/-!
# External coefficients and cell frames
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.External

open ArithmeticIntersections.Packet Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [F.Sound] [BasicAPI]
variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E] [MulAction Sym E]
variable (e : External F E) (he : e.Exact)

theorem suspends (h : F.Localized) (hs : Standard E)
    (hr : ∀ x, F.Regular (e.rankHom he x)) : Suspends (e.rankHom he) where
  regular := hr
  scale := rfl
  hangs A := ⟨e.framer A hs, fun s => (e.rep_inc (e.supported h (A s))).symm⟩

end OAI.NumberTheory.Langlands.BlochKato.Section.External
