module

public import OAI.NumberTheory.Langlands.ED.Mix.SceneAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.API

public section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith Filter
open Jet.Low

class SeedExposure : Prop where
  close {R : Arith} [Ambient R]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
      (h : SlotSetup l s) {w : ℝ} {g : Profile G} (ok : l.SlotOK 0 g)
      {i : Box L} (b : g ≤ i.profile)
      {C} {x : Bundle.Cut C} (hx : s.Core C x) (z) {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in Profile.edge (Steps l g) z,
      flag l i g w j.2 ≤ flag l i g w j.1 ∧
      dist (grade l i g w C (l.seedJet s w g C x) j.1 j.2)
        (cyl l i g w C (s.act C z x) j.1 j.2) ≤ t.mult * (j.2-j.1).mass * e

end OAI.NumberTheory.Langlands.ED.Mix
