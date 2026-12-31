module

public import OAI.NumberTheory.Langlands.MotionContact
public import OAI.NumberTheory.Langlands.TimeGroup.Marginal

/-! Time marginal interface for local contacts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.MeasureTheory Set

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Positive time marginal (P2 §20.3). -/
class ContactMarginal : Prop where
  positive (x : PlacePt K) :
    (x.contact.map (fun z => z.1.toAdd)).restrict (Ioi 0) =
      TimeGroup.positiveMarginal x.rational.period

def TimeGroup.plusMarginal : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun t => ENNReal.ofReal (1 / (2 * (1 - Real.exp (-t)))))

/-- Existence of the real plus-part marginal (P2 22.9, from Artin
projection distinguishing the two signs at infinity). -/
class ContactPlus : Prop where
  plus (x : PlacePt K) (h : x.rational.period = 0) :
    ∃ H : OpenSubgroup K,
      ((x.contact.restrict {z | z.2 ∈ H}).map (fun z => z.1.toAdd)).restrict (Ioi 0) =
        TimeGroup.plusMarginal

variable {K} [ContactMarginal K] (x : PlacePt K)
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (q : K →ₜ* G)

lemma PlacePt.marginalOn :
    ((x.contactOn q).map (fun z => z.1.toAdd)).restrict (Ioi 0) =
      TimeGroup.positiveMarginal x.rational.period := by
  rw [← ContactMarginal.positive x]
  ext s hs
  have hs' := hs.inter (measurableSet_Ioi (a := (0:ℝ)))
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      Measure.map_apply continuous_fst.toAdd.measurable hs',
      Measure.map_apply continuous_fst.toAdd.measurable hs', contactOn,
      mapOffOne_apply (f := TimeGroup.map q) (by fun_prop)
        (continuous_fst.toAdd.measurable hs') (fun h => lt_irrefl (0:ℝ) h.2)]
  rfl

end OAI.NumberTheory.Langlands
