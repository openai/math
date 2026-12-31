module

public import OAI.NumberTheory.Langlands.Witness
import OAI.NumberTheory.Langlands.OverlapExt
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-!
# Full-level witness from Lie-level witnesses
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open _root_.MeasureTheory TimeGroup _root_.Filter Set Profile Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]

/-- Cylindrical core. -/
def Cyl (A : Profile K) : Prop :=
  ∃ q : LieQuotient K, ∃ B : Profile q.G, A = B.pull q.proj

omit [T2Space K] [SecondCountableTopology K] in
theorem Cyl.eventually {A : Profile K} (h : Cyl A) :
    ∀ᶠ q : LieQuotient K in atTop, ∃ B : Profile q.G, A = B.pull q.proj := by
  obtain ⟨p,B,rfl⟩ := h
  filter_upwards [eventually_ge_atTop p] with q h
  refine ⟨B.pull (LieQuotient.projOfLE h), ?_⟩
  ext ⟨u,v⟩
  simp

theorem core_cyl {O : Overlaps K} {m : ℝ} {μ : Measure (TimeGroup K)}
    (h : ∀ q : LieQuotient K,
      OverlapLaw (mapOffOne (TimeGroup.map q.proj) μ) m
        (fun w d A E => O w d (A.pull q.proj) (E.pull q.proj))) :
    OverlapCore Cyl μ m O where
  lower pa pu pe hu hc _ _ ha he hd hfee := by
    obtain ⟨q,⟨A,rfl⟩,⟨U,rfl⟩,E,rfl⟩ := (pa.eventually.and (pu.eventually.and pe.eventually)).exists
    have hs := q.proj_surjective
    have hz : Surjective (TimeGroup.map q.proj) := (TimePreserving.map _).surjective hs
    rw [mass_pull A _ hs] at ha ⊢
    rw [mass_pull E _ hs] at he
    have hu' := image_eq_zero_of_notMem_tsupport hu
    rw [pull_apply, map_one] at hu'
    rw [fee_pull _ _ hu'] at hfee
    refine (h q).erode ?_ ha.le he.le hd hfee
    intro a z ha hz'
    obtain ⟨a,rfl⟩ := hz a
    obtain ⟨z,rfl⟩ := hz z
    rw [← map_mul]
    exact ((covers_grow ..).mp hc _ ((A.pull q.proj).shadow_mem (x := a) ha)
      _ ((U.pull q.proj).shadow_mem (x := z) hz')).le
  upper pa pe pu hu hc _ _ hw hd hfee := by
    obtain ⟨q,⟨A,rfl⟩,⟨U,rfl⟩,E,rfl⟩ := (pa.eventually.and (pu.eventually.and pe.eventually)).exists
    have hs := q.proj_surjective
    have hz : Surjective (TimeGroup.map q.proj) := (TimePreserving.map _).surjective hs
    rw [mass_pull A _ hs, mass_pull E _ hs] at hw
    have hu' := image_eq_zero_of_notMem_tsupport hu
    rw [pull_apply, map_one] at hu'
    rw [fee_pull _ _ hu'] at hfee
    have hc' : Caps A E U := by
      intro a z ha he
      obtain ⟨a,rfl⟩ := hz a
      obtain ⟨z,rfl⟩ := hz z
      rw [← map_mul] at he ⊢
      refine le_of_lt (hc (z,_) ?_)
      exact (mem_upper ..).mpr ⟨_, (A.pull q.proj).shadow_mem (x := a) ha,
        _, (E.pull q.proj).shadow_mem (x := a*z) he, Prod.ext (inv_mul_cancel_left a z) rfl⟩
    have hd' : Disjoint (support A) (support E) := by
      apply disjoint_left.mpr
      intro a ha he
      obtain ⟨a,rfl⟩ := hz a
      exact @disjoint_left.mp (Dense.away_of_upper hc hu) a
        (subset_closure ha) (subset_closure he)
    rw [crossing_pull _ hs, fee_pull]
    · exact (h q).at_cap hd' hc' hw.le hd hfee
    · refine A.interaction_eq_zero _ (.of_forall fun a => ?_)
      rw [mul_one]
      by_contra! hn
      exact disjoint_left.mp hd' hn.1 hn.2

omit [T2Space K] in
theorem OverlapLaw.change {O O' : Overlaps K} {m : ℝ} {μ : Measure (TimeGroup K)}
    (h : OverlapLaw μ m O) (eq : ∀ w, 0 ≤ w → ∀ d A E, O' w d A E = O w d A E) :
    OverlapLaw μ m O' where
  erode h' _ _ ha he hd hfee := by
    rw [eq _ ((mass_nonneg _).trans ha)]
    exact h.erode h' ha he hd hfee
  length h' _ hw := by
    simp_rw [eq _ ((add_nonneg (mass_nonneg _) (mass_nonneg _)).trans hw)]
    exact h.length h' hw
  at_cap h' _ hc _ _ hw hd hfee := by
    rw [eq _ ((add_nonneg (mass_nonneg _) (mass_nonneg _)).trans hw)]
    exact h.at_cap h' hc hw hd hfee

/-- Inverse limit of contact measures. -/
def Coalesces (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [CompactSpace K] : Prop :=
  ∀ (ν : (q : LieQuotient K) → Measure (TimeGroup q.G)),
    (∀ q, FiniteOffOne (ν q)) →
    (∀ {q r} (h : q ≤ r),
      ν q = mapOffOne (TimeGroup.map (LieQuotient.projOfLE h)) (ν r)) →
    ∃ μ, FiniteOffOne μ ∧ ∀ q, mapOffOne (TimeGroup.map q.proj) μ = ν q

open ArithmeticIntersections Arith Tower.Level

variable [HaveAtlas] [Windows] [HaveSC] [Pull] [RankQuotients.{0}] [EvalRank] [ChamberGrade]

theorem witnessed {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    (hc : Coalesces T.K) (hd : FillsRoofs (Cyl (K := T.K)))
    (h : ∀ q : LieQuotient T.K, (lie q).Witnessed)
    (L : T.Level) : L.Witnessed := by
  cases L with
  | lie q => exact h q
  | full =>
    intro v e
    let ν (q : LieQuotient T.K) := (lie q).contact ((lie q).compactPt v e)
    obtain ⟨μ,hμ,hν⟩ := hc ν (fun q => ((h q).witness v e).1)
      (fun {q r} hqr => Witnessed.map (show lie q ≤ lie r from hqr) (h _) (h _) v e)
    refine ⟨μ,hμ,?_⟩
    intro r t l hl
    have := Windows.specContact B (B.compact v)
    refine overlapLaw_of_core (e.tapeOverlap_base _ (Windows.packet hl).toRankedPackets)
      (core_cyl (K := T.K) ?_) hd hμ
    intro q
    rw [hν]
    refine (((h q).witness v e).2 (hl.lie q)).change ?_
    intro w hw d A E
    have hh (A : Profile q.G) :
        l.kernel w (A.pull q.proj) = (l.post q.proj).kernel w A :=
      Pull.kernel (lie q).le_full hl w hw A
    unfold Place.Eval.tapeOverlap
    rw [hh, hh]

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
