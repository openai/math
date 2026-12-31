module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetGap
public import OAI.NumberTheory.Langlands.PointBand
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-! Through a band on braid pair, as a sp-gap in the ambient tape. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [R.NeutralTensor]
  {l : t.Label G} {s : Sample P G}
  {w : ℝ} {b : Profile G}

structure Beam (l : t.Label G) (s : Sample P G) (w : ℝ) (b : Profile G) : Prop where
  gen : GenericLaws l s
  slots : l.HasSlots
  pj : l.PortJets s
  band : BandTheory l s
  ok : l.SlotOK w b
  inc : (l.slots.inc w 0 b).IsIso
  jet : s.plate.HasJet s.plate l s w 0 b
  grade : (s.plate.realizeGrade l w 0 b).IsIso

local notation "S" => s.plate

theorem Beam.gap (h : Beam l s w b)
    {P₀ : Port L} (hb : P₀.Broad w b) (hr : (P₀.S t w).Rational (P₀.F l w b))
    {X : R.N} {p q : (s.plate.F.bundle X).Cut}
    (hp : (s.plate.F.bundle X).Rational p) (hq : (s.plate.F.bundle X).Rational q)
    {Y Z} (e : s.plate.realize.cut p = Y) (e' : s.plate.realize.cut q = Z)
    (hy : s.Core (R.ofN X) Y) (hz : s.Core (R.ofN X) Z) (x : Point R) :
    ((R.ofN X).tensor (P₀.S t w)).Rational (Jet.jet l s P₀ w b (R.ofN X) Y) ∧
    ((R.ofN X).tensor (P₀.S t w)).Rational (Jet.jet l s P₀ w b (R.ofN X) Z) ∧
    t.mult * (b.mass * s.plate.H.rk ((s.plate.F.bundle X).sat q).quot -
      s.band l (x.restrict s.plate.realize.toMap) 0 b
      ((s.plate.F.bundle X).sat p ⊔ (s.plate.F.bundle X).sat q).quot) =
    x.spGap ((R.ofN X).tensor (P₀.S t w)) (Jet.jet l s P₀ w b (R.ofN X) Y)
      (Jet.jet l s P₀ w b (R.ofN X) Z) := by
  obtain ⟨rp, rq, g⟩ := h.jet.gap h.grade x.read hp hq
  rw [e] at rp g; rw [e'] at rq g
  obtain ⟨f, hf, cover⟩ := cover_grade (X := R.ofN X) h.gen h.slots h.pj h.ok hb hr h.inc
  obtain ⟨ry, rz, g'⟩ := x.read.gap_pull_epic _ f hf rp rq (cover hy) (cover hz)
  refine ⟨ry, rz, ?_⟩
  let y := x.restrict s.plate.realize.toMap
  have r := y.read.precomp (s.plate.jet S l s w 0 b).exactC.rightExact
  have wd := h.band.width (h.band.zeroGrade h.ok) y
  rw [x.spGap_eq ry rz, ← g', mul_sub]
  refine Eq.trans ?_ g
  refine Eq.trans ?_ (r.gap_eq _ _).symm
  have := hq.isSat.2
  rw [← (h.band.probe_zero h.ok y).bundle, wd, wd]

end OAI.NumberTheory.Langlands.FundamentalCurve
