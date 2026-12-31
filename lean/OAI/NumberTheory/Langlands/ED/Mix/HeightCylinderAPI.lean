module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightKernelAPI
public import OAI.NumberTheory.Langlands.ED.Mix.Patch.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.AtSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TwistMover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost

/-! # Main cylinder estimate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections FundamentalCurve Arith

section
variable {G : Type} [Group G] {R : Arith} [R.NeutralTensor]
  (D : R.wires.SubRightAct (TimeGroup G)) (c : Bool)

abbrev Pool := Cylinder (D.sub.horiz c).F R.nInclT

def viaMover (z : TimeGroup G) : (via D c z).Mover (D.sub.horiz c).F R.nInclT :=
  (D.translate c z).mover.seq (D.sub.horiz c).realize.mover

theorem viaCoh (z : TimeGroup G) : (viaMover D c z).Coh :=
  (D.translate c z).coh_mover.seq (D.sub.horiz c).realize.coh_mover

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

def slotMover (T : HStage R) (l : t.Label G) (s : Sample P G) (w : ℝ) (g : Profile G) :
    (atJet D c T l s w g).Mover (D.sub.horiz c).F R.nInclT :=
  ((D.sub.stage c).jetMover T l s w 0 g).seq T.realize.mover

end

class CylinderAPI : Prop where
  usc
      {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {R : Arith} [R.NeutralTensor] [R.Coherent] {D : R.wires.SubRightAct (TimeGroup G)}
      (hc : D.IsContinuous) (hs : D.ScalesDegree)
      {c} (hf : c = true → R.FormComplete)
      (X : Pool D c) :
    UpperSemicontinuous (fun z => (X.patch (viaMover D c z)).d)
  full
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Ambient R]
      {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
      (h : SlotSetup l s)
      {D : R.wires.SubRightAct (TimeGroup G)} (hd : s.D = D)
      {c c' : Bool} (hf : c = true → R.FormComplete) (hle : c ≤ c')
      {T : HStage R} (ht : T.Valid c')
      (X : Pool D c)
      (w : ℝ) {g : Profile G} (hg : T.SlotOK l 0 g)
      {f : TimeGroup G → ℝ} (cont : Continuous f)
      {u : ℝ} (hu : 0 ≤ u)
      (rate : ∀ z ∈ tsupport g, (X.patch (viaMover D c z)).Full u (f z))
      (r : (X.patch (slotMover D c T l s w g)).rank = t.mult * g.mass * u) :
    (X.patch (slotMover D c T l s w g)).d ≤
      ↑(u * (l.slots.slot w g).deg + t.mult * ∫ z, g z * f z ∂TimeGroup.kappa G)
  cost
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
      {m : PrimeMotion P G} {l : t.Label G} [Ambient R] (h : l.UnitPhase m)
      {close : Bool} (hc : close = true → R.FormComplete) (v : Place R)
      (w : ℝ) {g : Profile G} (hg : l.SlotOK 0 g) :
    ∃ C : ℝ, ∀ (X : Pool m.D close) (c : ℝ) {f : TimeGroup G → ℝ} (_ : Continuous f)
        {n u : ℝ} (_ : 0 ≤ n) (_ : 0 ≤ u)
        (_ : ∀ z ∈ tsupport g, (X.patch (m.movedMover close v c z)).Budget n u (f z)),
      let Y := X.patch (m.slotMover close l (w + c) g)
      Y.rank ≤ g.mass * u ∧
        Y.d ≤ ↑(u * (l.slotCost g + (w - g.mass) * g.moment) +
          (∫ z, g z * f z ∂TimeGroup.kappa G) +
          (n+C) * (g.mass * u - Y.rank))

end OAI.NumberTheory.Langlands.ED.Mix
