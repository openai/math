module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalAtSlotAPI
public import OAI.NumberTheory.Langlands.Floor
public import OAI.NumberTheory.Langlands.ED.Landing
public import OAI.NumberTheory.Langlands.ED.Mix.RenewalBound
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
import OAI.NumberTheory.Langlands.MoveRate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.JetInfo

/-! # Width prices in renewal -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith FundamentalCurve Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {L : ℝ} {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
  {I : Type} {U : UFrame I} {S : Arith} {p : Passage U (fun _ => R) S}
  {m : PrimeMotion P G} {l : t.Label G} {close : Bool} (h : Provision l m close)
  {w : ℝ} {g : Profile G} (hg : l.SlotOK 0 g)

include h hg in
theorem slot_facts : SlotFacts m close l w g :=
  h.facts (hg.any_width w)

variable [Division] {d : Type} [Fintype d]
    {X : I → RelDiagram d (m.horiz close).R} {c : I → ℝ}
    {A B : Diagram d S.B}

/-- The two basic prices (rank and shifted degree) at each width. -/
structure Baseline (X : I → RelDiagram d (m.horiz close).R) (U : UFrame I)
    (c : I → ℝ) (B : Diagram d S.B) : Prop where
  rank W : Tendsto (fun i => (X i W).rank) U.f (𝓝 (brank (B W)))
  deg W : Tendsto (fun i => (X i W).deg + c i * (X i W).rank) U.f (𝓝 (bdeg (B W)))

include h hg in
theorem Baseline.slot (k : Baseline X U c B)
    (sl : Lands p (fun i => (X i).post (m.atSlot close l (w + c i) g)) A) (W) :
    brank (A W) = g.mass * brank (B W) ∧
    bdeg (A W) = brank (B W) * price l g w + bdeg (B W) * g.moment := by
  have f i : SlotFacts m close l (w + c i) g := slot_facts h hg
  obtain ⟨b⟩ := sl
  constructor
  · exact tendsto_nhds_unique (b.bridge W).tendsto_rank
      (((k.rank W).const_mul _).congr fun i => ((f i).rank _).symm)
  · refine tendsto_nhds_unique (b.bridge W).tendsto_deg
      ((((k.rank W).mul_const _).add ((k.deg W).mul_const _)).congr fun i => ?_)
    exact Eq.symm ((rate_bundle (f i).affine _).trans (by unfold price; ring))

variable {v : Place R}

include h

theorem baseline_of_lands
    (base : Lands p (fun i => (X i).post (m.moved close v (c i) 1)) B) :
    Baseline X U c B := by
  obtain ⟨b⟩ := base
  refine ⟨fun W => (b.bridge W).tendsto_rank.congr fun i =>
    h.translate.moved_rank v (c i) 1 _, ?_⟩
  exact fun W => (b.bridge W).tendsto_deg.congr fun i =>
    (h.translate.moved_deg v (c i) 1 _).trans (by simp)

theorem Baseline.moved (k : Baseline X U c B)
    {z : I → TimeGroup G} {r} (hz : Tendsto z U.f (𝓝 r))
    (sl : Lands p (fun i => (X i).post (m.moved close v (c i) (z i))) A) (W) :
    brank (A W) = brank (B W) ∧ bdeg (A W) = bdeg (B W) * r.scale := by
  obtain ⟨b⟩ := sl
  have law := h.translate
  constructor
  · exact tendsto_nhds_unique (b.bridge W).tendsto_rank
      ((k.rank W).congr fun i => (law.moved_rank v (c i) (z i) _).symm)
  · rw [mul_comm]
    exact tendsto_nhds_unique (b.bridge W).tendsto_deg
      ((((TimeGroup.continuous_scale.tendsto r).comp hz).mul (k.deg W)).congr fun i =>
        (law.moved_deg v (c i) (z i) _).symm)

end OAI.NumberTheory.Langlands.ED.Mix
