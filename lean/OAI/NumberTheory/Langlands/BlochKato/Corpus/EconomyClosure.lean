module

public import OAI.NumberTheory.Langlands.BlochKato.Corpus.Economy
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Activation
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Zoom.Seal
import OAI.NumberTheory.Langlands.BlochKato.Sheets.Permit.Receipt
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Fund
import OAI.NumberTheory.Langlands.BlochKato.Joint.Visibility
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure
import OAI.NumberTheory.Langlands.BlochKato.Crossover.SquareClosure
import OAI.NumberTheory.Langlands.BlochKato.Transverse.VarianceClosure

/-!
# Economy in any valid family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Section Sheets Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [T2Space G]
  {B : Surface G} {F : Fam B.D}
open scoped Section.Closed

theorem economy (v : B.score.Valid) (fin : B.goodᶜ.Finite)
    (h : F.Valid) (c : Corners F) : ∃ R, Economy R c := by
  obtain ⟨R, book⟩ := Transverse.book v fin h c
  have : F.Sound := ⟨h⟩
  have a := book.valid.affine
  have adm := a.toAdmFacts
  have jet := book.valid.toJetLaws
  have raw := Crossover.recognition F
  obtain ⟨joint, sup, axes⟩ := Joint.activation F.rr raw
  have price := Price.laws F.ax F.rr raw joint a v.dense
    (fun _ hm _ _ hc _ => Fam.Model.fund_le a v.dense hm hc)
  have zoom := Zoom.sealedJets book.survey joint
  have perm {M : F.Model} (hm : M.Admissible) := Permit.laws jet hm
  exact ⟨R, {
    valid := h
    foundations := F.foundations
    cells := F.rr
    raw := raw
    joint := joint
    supplement := sup
    axes := axes
    models := models adm
    resolution := book
    price := price
    admissibility := price.matching ⟨bot_le, F.rr.regular_bot, F.rr.regular_top⟩
    mixed := Mixed.bound jet adm price
    zoom := zoom
    reads := zoom.reads
    widthRigidity := fun hm =>
      Zoom.Reads.widthRigidity zoom.reads hm.finite (book.leaves _ hm).rigidity
    permit := perm
    tilt := fun hm _ hp => Tilt.laws (atlas adm jet book.proj book.cal hp hm)
    exchange := fun hm =>
      exchange hm (book.leaves _ hm).fair (book.cover _ hm) (perm hm) price
  }⟩

open _root_.MeasureTheory Permit

omit [SecondCountableTopology G] [T2Space G] in
/-- Read at all large depths, also in the phase-varying panel case. -/
theorem permit_full (v : F.Valid) {R : Radar F} (jet : R.JetLaws)
    {p} (hp : p ∈ B.good) {M : F.Model} (hm : M.Admissible)
    {b : Basin F p} {k : PhasePair G p → F}
    {P : SimpleFunc (PhasePair G p) (Curve b.m)}
    (h : Centered R M b) (hk : Allowed R M k) (r : Read R b P k) :
    ∀ᵐ z ∂legMeasure G p, ∀ s : b.m.Index,
      Trail s.val (fun t => R.j p z (F.triangle p s.val t (k z))
        (b.Y z s (t+(P z).eval s.val))) 0 0 := by
  have : F.Sound := ⟨v⟩
  exact Permit.full jet hp hm h hk r

end OAI.NumberTheory.Langlands.BlochKato.Corpus
