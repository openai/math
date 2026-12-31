module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Panel

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Placement
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FramePair
import OAI.NumberTheory.Langlands.CocycleCalculus
import OAI.NumberTheory.Langlands.Meter.Law

/-!
# Calibration of an observation

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology


variable [Division] {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {S : Arith} [Full S]
variable {s : Scalar S} {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V} {ε ρ : ℝ}
variable {ν : Measure (Pair q d V)} {j : d} {t : TimeGroup G}
variable {A : FramedList Q Unit (Columns q d V)}
variable [FrameAPI]

theorem Ready.pair (h : Ready M s r F) (ha : A.Valid s r) : PairRules s r A F :=
  FrameAPI.pair h.valid h.edge ha h.reference.valid

theorem Predicts.partner (a : Predicts M s r F ε ρ ν j t A) (h : Ready M s r F) :
    Partner s r (partner A j t) F := by
  have hf := continuous_column (q := q) (V := V) j t
  refine ⟨(FrameAPI.frame h.valid h.edge a.valid).map _ hf.measurable,
    ⟨_, h.good.compact.image hf, ?_⟩, a.neutral, ?_⟩
  · change ∀ᵐ y ∂(A.m.map _ hf.measurable).law, _
    rw [Meter.law_map]
    apply (ae_map_iff hf.measurable.aemeasurable (p := fun y => y ∈ column j t '' M.K)
      (h.good.compact.image hf).measurableSet).mpr
    exact a.near.mono fun y hy => ⟨y,hy.1,rfl⟩
  · intro x y E hE
    dsimp only
    obtain ⟨he,hp⟩ := (h.pair a.valid).map _ _ hf.measurable measurable_id
    have hg := (hf.measurable.prodMap (measurable_id (α := d → V))).prodMap
      (measurable_id (α := Rotation V))
    have he' := congrArg Meter.law he
    unfold FrameBridge.partner
    rw [← F.map_id, hp _ _ _ hE, a.price _ _ (hg hE), he']
    erw [Meter.law_map, a.law, setIntegral_map hE ?_ hg.aemeasurable]
    · congr 1
      ext y
      simp [square,combo,column]
    · unfold combo
      exact Continuous.aestronglyMeasurable (by fun_prop)


section prob
variable {Y : Type} [MeasurableSpace Y] {X : S.B}

omit [Division] [Full S] [FrameAPI] in
theorem label_prob (m : Label X Y) (h : 0 < brank X) : IsProbabilityMeasure m.law := by
  let : Nontrivial ((Spec.wires S).pred X) := by
    refine ⟨⊤, ⊥, fun h' => ?_⟩
    have eq := congrArg rk h'
    erw [Sb.rk_top,Sb.rk_bot] at eq
    exact h.ne' eq
  infer_instance

end prob

theorem Predicts.narrow [PencilExtension.{0}] [Calibration] [DeviationAPI]
    (a : Predicts M s r F ε 1 ν j t A) (h : Ready M s r F) (hx : SplitsLater r) :
    Narrow M j ε t A.A := by
  have hp := (FrameAPI.frame h.valid h.edge a.valid).horizontal.pos
  let := label_prob A.m hp
  refine FrameBridge.narrow h.pos h.edge.neutral ?_ a.near
    (Calibration.partner h.valid h.edge hx h.reference (a.partner h) h.firm).firm
  intro W
  rw [← a.rank]
  exact a.valid.horizontal.rank h.valid W

theorem Ready.weave_prob (h : Ready M s r F) (ha : A.Valid s r) :
    IsProbabilityMeasure (A.weave F r).law := by
  refine label_prob _ ?_
  calc
    0 < brank (A.full 0) * brank (F.full 0) := mul_pos
      (FrameAPI.frame h.valid h.edge ha).horizontal.pos
      (FrameAPI.frame h.valid h.edge h.reference.valid).horizontal.pos
    _ = _ := (S.rank_tensor ..).symm


theorem Ready.marginals (h : Ready M s r F) (ha : A.Valid s r) :
    columnsLaw (A.weave F r).law = A.m.law ∧
    ((A.weave F r).law.map fun y => y.1.2) = F.m.law := by
  have thread : Thread s r A F := ⟨h.valid,h.edge.weak,ha,h.reference.valid⟩
  have fst : (A.weave F r).fst = A.m.pair F.m := thread.joint.fst_prod
  have law : (A.weave F r).law.map Prod.fst = A.m.law.prod F.m.law := by
    rw [← Meter.law_pair, ← fst]
    exact (Meter.law_map ..).symm
  let := label_prob A.m (FrameAPI.frame h.valid h.edge ha).horizontal.pos
  let := label_prob F.m (FrameAPI.frame h.valid h.edge h.reference.valid).horizontal.pos
  constructor
  · change (A.weave F r).law.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, law]
    exact measurePreserving_fst.map_eq
  · change (A.weave F r).law.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst, law]
    exact measurePreserving_snd.map_eq

theorem Predicts.columns (a : Predicts M s r F ε ρ ν j t A) (h : Ready M s r F) :
    columnsLaw ν = A.m.law := by
  rw [← a.law]
  exact (h.marginals a.valid).1

theorem Predicts.panel (a : Predicts M s r F ε ρ ν j t A) (h : Ready M s r F)
    {K} (hK : ∀ᵐ y ∂F.m.law, y ∈ K) :
    Panel M K ε ν := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← a.law]
    exact h.weave_prob a.valid
  · rw [← a.law]
    rw [← (h.marginals a.valid).2] at hK
    exact ae_of_ae_map (measurable_fst.snd.aemeasurable) hK
  · rw [a.columns h]
    exact a.near

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
