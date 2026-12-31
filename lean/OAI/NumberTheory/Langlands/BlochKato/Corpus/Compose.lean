module

public import OAI.NumberTheory.Langlands.BlochKato.Corpus.Shelf
public import OAI.NumberTheory.Langlands.BlochKato.Square.StudioTheory
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.ReserveAPI
public import OAI.NumberTheory.Langlands.BlochKato.Square.Geometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepFacts.FullSweep
import OAI.NumberTheory.Langlands.BlochKato.Corpus.Spanning
import OAI.NumberTheory.Langlands.BlochKato.Square.Viewer.Grounded
import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Closure

/-!
# Corpus composition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Section S7 Sheets Transverse
open scoped NNReal

open Square ArithmeticIntersections.Packet Fam

def Collects : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {ι : Type} [Uncountable ι] {S : Space} [Gated S] {A : Slots G ι S}
    (_ : B.score.Valid) (_ : B.goodᶜ.Finite) (_ : Payload A B.score)
    (p : Spines B A) {F} [Scene F] [Gates F] (a : Studio A p.axis F),
    Shelf a.viewer a.corners

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [F.Sound]
    {ι : Type} [Uncountable ι] {S : Space} {A : Slots G ι S} {V : Viewer A F}
    [ZoomGeometry]

private lemma pureBasis (h : F.Localized) (s : A.Seams) (g : V.Pure)
    (u : ∀ i, F.UnaryLaws i) : PureBasis V := by
  intro k
  have p := spanning V s h u k
  refine ⟨p, ?_⟩
  intro J
  change Spanning V k J → integral F k ⊆ J
  intro q
  cases k with
  | none =>
    intro x hx
    exact g J (fun i => q.slot i (.inl rfl)) q.ext q.joins q.meets _ hx.1
  | some i =>
    have hor (K) (k : Spanning V (some i) K) : HoriPure.Horizontal V i K :=
      ⟨k.slot i (.inr rfl), k.ext, k.joins, k.meets⟩
    refine HoriPure.straight_gen s h.focused g ?_ (hor _ q)
    exact ⟨hor _ p, fun hx => hx.1, fun hx => (hx.2 _ rfl).scale⟩

end

theorem collects_of
    [BasicAPI] [AxisAPI] [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
    [DivisorTheory] [GeometryTheory] [ZoomGeometry] [SweepAPI]
    (tensor : ∀ {D : DivSys} (F : Fam D) [F.Sound] [Scene F],
      F.Swept → F.Localized → Crossover.Sheet F ∧ F.Eaves)
    (biblio : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
      {B : Surface G}
      {F : Fam B.D}, B.score.Valid → B.goodᶜ.Finite → F.Valid → ∀ c : Corners F, ∃ R, Bibliography R c) :
    Collects := by
  intro G _ _ _ _ _ _ _ _ B ι _ S _ A v fin h p F _ _ a
  have : F.Sound := ⟨a.valid⟩
  obtain ⟨R,b⟩ := biblio v fin a.valid a.corners
  have sw := F.sweep a.swept a.loc
  obtain ⟨y,k⟩ := tensor F a.swept a.loc
  have z : F.Splice := by
    intro i n m A B ha hb fa fb
    have g x (h : F.ClearCut i x) := (((b.peel i).good x).mp h).2
    exact k i A B (fun j => g _ ⟨ha j,fa j⟩) (fun j => g _ ⟨hb j,fb j⟩)
  have f := foil a.viewer a.loc
  refine {
    loc := a.loc
    focused := a.loc.focused
    pureBasis := pureBasis a.loc h.toSeams a.pure b.unary
    grounded := a.viewer.grounded p a.fits h a.loc
    foil := f
    connects := connects a.viewer a.loc
    family := ⟨R,b⟩
    products := ⟨fun g => (F.ren g).rep, sw, sw.full, y,z⟩
    keeps := keeps b.nullity
    coefficient := ?_
  }
  intro lo hi ne
  obtain ⟨W,e,m,⟨c⟩⟩ := border a.viewer f a.corners ne
  exact ⟨W,e,c,biblio v fin m c⟩

end OAI.NumberTheory.Langlands.BlochKato.Corpus
