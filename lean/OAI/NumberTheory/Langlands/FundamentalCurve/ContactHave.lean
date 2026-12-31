module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Contact
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Tangent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave

/-!
# Contacts (P2 §20.3): main arithmetic interface

This file is a *specification* (`HaveContact`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections _root_.MeasureTheory _root_.Filter Function _root_.Topology

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
  {r : ℝ} {t : Tape B.P r} {l : t.Label L.K}

/-- Horizontal tangent tape properties. -/
structure PacketLaws (L : T.Level) {r : ℝ} {t : Tape B.P r} (l : t.Label L.K) :
    Prop extends l.RankedPackets where
  clear_tanKernel (x) {w} (hw : 0 ≤ w) (A) :
    (t.T w).Clear (L.tanKernel x l w A)
  rk_tanKernel (x) {w} (hw : 0 ≤ w) (A) :
    rk (L.tanKernel x l w A) = rk (l.kernel w A)
  antitone_tanKernel (x) {w} (hw : 0 ≤ w) : Antitone (L.tanKernel x l w)
  continuous_tanKernel (x) {w} (hw : 0 ≤ w) : Continuous (L.tanKernel x l w)
  tanKernel_smul (x) (z : L.Z) {w} (hw : 0 ≤ w) (A) :
    L.tanKernel (z • x) l w A = L.tanKernel x l w (A.right z)
  /-- Splitting at any nongeneric point, including off the compact orbits. -/
  split (x) {w} {A E : Profile L.K} (hw : A.mass + E.mass ≤ w)
      (h : Disjoint ((fun z => z • x) '' support A) ((fun z => z • x) '' support E)) :
    L.tanKernel x l w A ⊔ L.tanKernel x l w E = ⊤

/-- Tape laws at compact places. -/
structure TapeLaws (L : T.Level) [SecondCountableTopology L.K] [L.CompactLaws]
    {r : ℝ} {t : Tape B.P r} (l : t.Label L.K) : Prop extends L.PacketLaws l where
  tendsto_div (v e) {w} (hw : 0 ≤ w) (A E) :
    Tendsto (fun d => e.tapeOverlap (B.compact v).canSpec l w d A E / d) (𝓝[>] 0)
      (𝓝 (L.tanOverlap (L.compactPt v e).pt l w A E))
  overlapLaw (v e) :
    Contact.OverlapLaw (L.contact (L.compactPt v e)) t.mult
      (e.tapeOverlap (B.compact v).canSpec l)

/-- Contacts at a Lie level or at full level. -/
class ContactLaws (L : T.Level) [SecondCountableTopology L.K] [L.CompactLaws] : Prop where
  good_contact (x : L.CompactPt) :
    GoodContact (MulAction.stabilizer L.Z x) (L.contact x)
  contact_smul (x : L.CompactPt) (z : L.Z) :
    L.contact (z • x) = (L.contact x).map (fun y => z * y * z⁻¹)
  contactLaws {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} :
    L.IsTape l → L.TapeLaws l

namespace CompactPt
export ContactLaws (good_contact contact_smul)
end CompactPt
namespace IsTape
export ContactLaws (contactLaws)
end IsTape

variable [SecondCountableTopology L.K] [L.CompactLaws] [L.ContactLaws]

variable (L) in
theorem overlapLaw (hl : L.IsTape l) (v e) :
    Contact.OverlapLaw (L.contact (L.compactPt v e)) t.mult
      (e.tapeOverlap (B.compact v).canSpec l) :=
  hl.contactLaws.overlapLaw v e

theorem IsTape.rankedPackets (hl : L.IsTape l) : l.RankedPackets :=
  hl.contactLaws.toRankedPackets

end Tower.Level

class HaveLevelContact : Prop extends HaveSC, HaveCompact, HaveStabilizers where
  ratContact (B : Base) [B.Valid] (v : B.R.Place) : v.canSpec.Rat
  lawsContact {B : Base} [B.Valid] {T : Tower B} [T.Valid] (L : T.Level) : L.ContactLaws
  contact_map {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L M : T.Level} (h : L ≤ M) (v e) :
    L.contact (L.compactPt v e) =
      mapOffOne (TimeGroup.map (Tower.Level.projOfLE h)) (M.contact (M.compactPt v e))

attribute [instance] HaveLevelContact.lawsContact
namespace Tower.Level
export HaveLevelContact (contact_map)
end Tower.Level

instance [HaveLevelContact] {B : Base} [B.Valid] (T : Tower B) [T.Valid] : HasContact T.K where
  val := (Tower.Level.full : T.Level).contact
  good x := x.asCompactPt.good_contact
  equivariant _ x := x.asCompactPt.contact_smul _

theorem Tower.Level.contact_eq_contactOn [HaveLevelContact] {B : Base} [B.Valid]
    {T : Tower B} [T.Valid] (L : T.Level) (v e) :
    L.contact (L.compactPt v e) =
    ((Tower.Level.full : T.Level).compactPt v e).asPlacePt.contactOn L.proj :=
  HaveLevelContact.contact_map L.le_full v e

/-- Contacts and their laws. -/
class HaveContact : Prop extends HaveLevelContact where
  artinContact {B : Base} [B.Valid] (T : Tower B) [T.Valid] : ArtinContact T.K
  marginalContact {B : Base} [B.Valid] (T : Tower B) [T.Valid] : ContactMarginal T.K
  plusContact {B : Base} [B.Valid] (T : Tower B) [T.Valid] : ContactPlus T.K
  waveContact {B : Base} [B.Valid] (T : Tower B) [T.Valid] : WaveContact T.K

attribute [instance] HaveContact.artinContact HaveContact.marginalContact HaveContact.plusContact HaveContact.waveContact

end OAI.NumberTheory.Langlands.FundamentalCurve
