module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DaylightAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Pool.Weave
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.RealizationTheory

/-!
# Assembly giving daylight
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

theorem Pool.gathers_univ [LMS.RevalueAPI.{0}] (B : Base) [B.Valid] [Base.HaveHome] :
    Pool.Gathers (Set.univ : Pool B) := by
  intro I U _ small
  obtain ⟨r, hr⟩ := B.exists_dense_home U small
  refine ⟨r, hr, fun _ _ ↦ ⟨⊥, Set.mem_univ _, ?_⟩⟩
  intro p e s S V hV A u hu
  exact False.elim hu

theorem hasDaylight [BX.Theory] [Base.HaveHome] [AssemblyAPI] : DaylightAPI where
  daylight B _ T := by
    obtain ⟨u⟩ := (inferInstance : Nonempty BX.Basis)
    obtain ⟨_, b⟩ := BX.Theory.book
    obtain ⟨D, h⟩ := b B T u
    obtain ⟨m, _, s, d, p, hs, hd, hp, hj⟩ :=
      Pool.Gathers.weave (Pool.gathers_univ B) h.toValid (Set.mem_univ _)
    exact ⟨s, d, p, hs, hd, hp,
      hj.mono (sup_le le_sup_right (le_trans le_sup_right le_sup_left))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
