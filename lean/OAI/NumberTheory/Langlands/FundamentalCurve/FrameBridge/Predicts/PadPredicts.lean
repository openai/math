module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PadSight
import OAI.NumberTheory.Langlands.LabelTensor
import OAI.NumberTheory.Langlands.WireSys.OfCategory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-! Padding preserves predictions -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec
open scoped Ac

open _root_.MeasureTheory Filter
open scoped Analysis.Langlands.Frobenius Topology

variable [Division] [FrameAPI]
    {G : Type} [Group G] [TopologicalSpace G]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        [MeasurableSpace V] [BorelSpace V]
    {q : TimeMode G} {d : Type} [Fintype d]
    {M : Model q d V} {S : Arith} [Full S] {s : Scalar S}
    {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
    {ε ρ k : ℝ} {ν : Measure (Pair q d V)} {j : d} {t : TimeGroup G}
    {A : FramedList Q Unit (Columns q d V)}


omit [BorelSpace V] in
theorem Predicts.frame (ha : Predicts M s r F ε ρ ν j t A)
    (h : Ready M s r F) : FrameRules s r A :=
  FrameAPI.frame h.valid h.edge ha.valid

theorem Predicts.pad (ha : Predicts M s r F ε ρ ν j t A)
    (h : Ready M s r F) {N : S.B} (hN : Bundle.Neutral N)
    (hn : 0 < brank N) (hk : brank N = k) :
    Predicts M s r F ε (ρ * k) ν j t (A.pad N) := by
  obtain ⟨hl, hp⟩ := (FrameAPI.pair h.valid h.edge ha.valid h.reference.valid).pad N hn
  refine ⟨(ha.frame h).pad N hn, ?_, ?_, hl.trans ha.law, ?_, ?_⟩
  · rw [← ha.rank, ← hk]
    exact S.rank_tensor _ _
  · exact (ha.neutral.tensor hN).of_iso (S.obj.iso (padIso _ Q N).symm)
  · have hm : 0 < (Spec.wires S).mass N := by
      rw [show (Spec.wires S).mass N = brank N from WireSys.mass_ofCategory S.G (S.gen N)]
      exact hn
    change ∀ᵐ y ∂((A.m.cyl N).iso (padIso ..)).law, _
    rw [Meter.iso_law, Meter.cyl_law _ hm]
    exact ha.near
  · intro x E he
    rw [hp _ _ _ he]
    exact ha.price x E he

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
