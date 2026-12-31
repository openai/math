module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PadFits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Line
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-! Padding by constants -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec
open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {R S : Arith}
    (p : Passage U (fun _ => R) S)

theorem padArrives_of_iso {X : I → R.Bundle} (N : R.N)
    (h : ∀ i, Nonempty (IsoA (X i).obj (R.ofN N).obj)) :
    PadArrives p X (R.ofN N).rank := by
  have hn : ∀ᶠ i in U.f, (X i).Neutral :=
    .of_forall fun i => (R.neutral_ofN N).of_iso (h i).some
  have hr (i) : (X i).rank = (R.ofN N).rank :=
    R.rank_iso ((X i).mapIso (R.ofN N) (h i).some)
  have hX := UI.of_neutral ⟨_, .of_forall fun i => (hr i).le⟩ hn
  let b := p.bridge hX
  exact ⟨p.lim hX, b.neutral hn, tendsto_nhds_unique b.tendsto_rank
      (tendsto_const_nhds.congr (fun i => (hr i).symm)), ⟨b⟩⟩

variable {G : Type} [Group G] [TopologicalSpace G] [R.NeutralTensor]
    {L : PrimePlaces R} (m : PrimeMotion L G) (v : Place R)

theorem exists_valid_rank (N : R.N) (hn : 0 < (R.ofN N).rank) :
    ∃ J : Padding I m false, ValidRank p v J (R.ofN N).rank := by
  let H := m.horiz false
  refine ⟨⟨fun _ => H.F.bundle N, fun _ => 0⟩, hn, ?_, ?_⟩
  · refine padArrives_of_iso p N fun _ => ?_
    change Nonempty (IsoA ((m.D.twist false v 0).bundle (H.F.bundle N)).obj _)
    rw [m.D.twist_bundle, zero_div]
    exact ⟨(v.shiftUnit _).trans (H.realize.ciso N)⟩
  · intro z _ _
    refine padArrives_of_iso p N fun i => ?_
    let t := m.D.translate false (z i)
    change Nonempty (IsoA ((m.D.moved false v 0 (z i)).bundle (H.F.bundle N)).obj _)
    rw [WireSys.SubRightAct.moved, AddMap.seq_bundle, m.D.twist_bundle, mul_zero, zero_div]
    exact ⟨(v.shiftUnit _).trans
      ((H.realize.c.iso (t.ciso N)).trans (H.realize.ciso N))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
