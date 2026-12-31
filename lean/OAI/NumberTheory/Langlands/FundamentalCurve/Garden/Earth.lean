module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Terrain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
import OAI.NumberTheory.Langlands.WireSys.Sub.Intrinsic

/-! # Terrain from an ambient unit phase -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}

/-- Both slot depth laws descend from the wall (cf. `Jet.Low.Beam`). -/
lemma depth (ok : l.HasSlots) (ht : t.Valid) (dep : t.Depth) : Depth l := by
  intro p u w f B hp le hf fit
  have d := ok.valid
  have a : l.slots.OK u f := hf.all_width u
  have b : l.slots.OK w f := hf.all_width w
  have square := (d.boxMap_rad B hp a fit le).symm
  exact ⟨(ht.lower B hp le).of_epi (d.boxMap_epic B a fit) square,
    ((P.place p).tailLE_epi (ht.sharp B hp le).generic (d.sharp hp a le).generic
      (d.boxMap_epic B b fit) square).capturesLoss (dep.capture hp B le)
      (B.upperDepth_nonneg p (sub_nonneg.mpr le))⟩

variable [SetupPricesAPI] [HaveTapeExact] [HaveTapeDepth]

lemma staples (h : Fair l m) : Staples l m := by
  let := h.ambient
  exact ⟨h.toUnitPhase,⟨h.tape.exact,h.full⟩,h.prices,
    depth h.prices.slots h.tape h.tape.depth⟩

variable [ProvisionAPI]
variable [R.NeutralTensor]
variable [Division] [Division.Laws] [PencilExtension.{0}]

lemma terrain (h : Fair l m) (hs : s.Valid) : Terrain l m s := by
  let := h.ambient
  have hv : (m.scalar s false).Valid := m.D.sub.scalar_valid hs _
  exact ⟨staples h,hs,hs.effective,hs.isHeight,h.provision.toDanceDeck,hv,hv.effective⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
