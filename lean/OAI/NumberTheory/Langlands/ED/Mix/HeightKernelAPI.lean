module

public import OAI.NumberTheory.Langlands.ED.Mix.MixKernel
public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.LevelSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Jet
public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.WireSys.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# USC and an exact mixed slot bound

Replacing some uses of `fc:ht:mixed-slot`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections FundamentalCurve Arith

section
variable {G : Type} [Group G] {R : Arith} [R.NeutralTensor]
  (D : R.wires.SubRightAct (TimeGroup G)) (c : Bool)

/-- Translation followed by realization. -/
abbrev via (z : TimeGroup G) : AddMap (D.sub.horiz c).R R :=
  (D.translate c z).toAddMap.seq (D.sub.horiz c).realize.toAddMap

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

/-- Jet followed by realization. -/
abbrev atJet (T : HStage R) (l : t.Label G) (s : Sample P G) (w : ℝ) (g : Profile G) :
    AddMap (D.sub.horiz c).R R :=
  ((D.sub.stage c).jet T l s w 0 g).seq T.realize.toAddMap

end

class KernelAPI [Division] : Prop where
  usc
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {R : Arith} [R.NeutralTensor] [R.Coherent] {D : R.wires.SubRightAct (TimeGroup G)}
      (hc : D.IsContinuous) (hs : D.ScalesDegree)
      {c} (hf : c = true → R.FormComplete)
      {neg} (k : Test neg)
      (X : RelDiagram Unit (D.sub.horiz c).R) (Y : RelDiagram Unit R) :
    UpperSemicontinuous (fun z => k.degree (X.post (via D c z)) Y)
  upper
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Ambient R]
      {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
      (h : SlotSetup l s)
      {D : R.wires.SubRightAct (TimeGroup G)} (hd : s.D = D)
      {c c' : Bool} (hf : c = true → R.FormComplete) (hle : c ≤ c')
      {T : HStage R} (ht : T.Valid c')
      {neg} (k : Test neg)
      (X : RelDiagram Unit (D.sub.horiz c).R) (Y : RelDiagram Unit R)
      (w : ℝ) {g : Profile G} (hg : T.SlotOK l 0 g)
      {f : TimeGroup G → ℝ} (cont : Continuous f)
      (u : ℝ)
      (rank : ∀ z, k.rank (X.post (via D c z)) Y = u)
      (degree : ∀ z ∈ tsupport g, k.degree (X.post (via D c z)) Y ≤ (f z : EReal))
      (slot : k.rank (X.post (atJet D c T l s w g)) Y = t.mult * g.mass * u) :
    k.degree (X.post (atJet D c T l s w g)) Y ≤
      ↑(u * (l.slots.slot w g).deg + t.mult * ∫ z, g z * f z ∂TimeGroup.kappa G)

end OAI.NumberTheory.Langlands.ED.Mix
