module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Strong.NeutralEmb
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.ActOver

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action

open Arith

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
    {P : PrimePlaces R} {Q : PrimePlaces S}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {s : Sample P G} {t : Sample Q G} {m : Map R S}

/-- If core families transport, the extension respects horizontal cuts and action. -/
theorem carries (hs : s.Action) (ht : t.Action) (hm : m.Strong)
    (h : ∀ (A : R.Bundle) F, s.IsCoreFamily A F →
      t.IsCoreFamily (m.bundle A) (fun z => m.g.sub (F z))) :
    hm.wireEmb.Carries s.D t.D where
  maps := by
    intro X p hp
    obtain ⟨F,hF,e⟩ := (hs.D_mem _).mp hp
    rw [ht.D_mem]
    rw [hm.wireEmb_app, ← e]
    exact ⟨_, h _ _ hF, rfl⟩
  eval := by
    intro z X p hp
    obtain ⟨F,hF,e⟩ := (hs.D_mem _).mp hp
    rw [hs.D_eval, ht.D_eval, hm.wireEmb_app, hm.wireEmb_app, ← e, ← hs.eq_act hF]
    exact (ht.eq_act (h _ _ hF) z).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action
