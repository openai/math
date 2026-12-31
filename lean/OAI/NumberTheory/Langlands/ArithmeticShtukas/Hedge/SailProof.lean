module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.AlignedCover
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.StandardReversalCore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Reflex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-!
# Aligned actions of Lie levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

variable [SingleLevelActionAPI] [EvalSimplex] [TangentAPI] [HaveCanSpec]
variable {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R} (d : B.Dual E r)

theorem aligned_level
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} {n : PrimeMotion E.P G}
    (hm : m.IsLevel) (hn : n.IsLevel) (hr : m.retained = n.retained)
    (vel : ∀ p e f, (d.prime p).Matches e f → m.h p e = n.h p f) :
    Aligned r m.D n.D := by
  have c : d.Corresponds m.sample n.sample := {
    vel := vel
    sel p e f _ := by simp [PrimeMotion.sample, hr]
  }
  have sm := hm.sampleAction
  have sn := hn.sampleAction
  suffices g : Aligns r m.sample.D n.sample.D from ⟨g, g.symm⟩
  refine ⟨?_, ?_⟩
  · intro X p
    rw [sn.D_mem, sm.D_mem]
    exact c.core (B.R.ofN X) p
  · intro z X p hp
    rw [sn.D_eval, sm.D_eval]
    have h := (sm.D_mem _).mp hp
    have w := (c.isCoreFamily (B.R.ofN X) _).mpr h.family
    have e := sn.eq_act w z
    rw [h.act_one] at e
    exact e.symm

variable [ScalarLevelAPI]

include d

theorem aligned_scalar : Aligned r B.D E.D :=
  aligned_level d (ScalarLevelAPI.level B) (ScalarLevelAPI.level E) rfl (fun _ _ _ _ => rfl)

theorem exists_aligned_cover
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {D : B.R.wires.SubRightAct (TimeGroup G)} (w : IsCover B D) :
    ∃ F, IsCover E F ∧ Aligned r D F := by
  obtain ⟨F, h⟩ := exists_aligned r D
  exact ⟨F, h.cover (aligned_scalar d) w, h⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
