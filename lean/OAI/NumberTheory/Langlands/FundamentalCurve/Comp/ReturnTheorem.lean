module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ToricReturn.ComponentToricReturn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Returns
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.FrameSource.ComponentFrameSource
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse.Pop
import OAI.NumberTheory.Langlands.Base.Good

/-! Assembly of toric return. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections
open FundamentalCurve.Toric

theorem toricReturn [Base.HaveDual] [Arith.HaveGroupingKit]
    [FrameSource] [FrameReturn] (p : WithPassive) : ToricReturn := by
  intro B _ T _ q _
  obtain ⟨_,_,_,d⟩ := B.exists_dual
  obtain ⟨f,-,u⟩ := FrameSource.frames d.symm T q
  refine ⟨?_,?_⟩
  · intro y
    exact (f.often (Nat.cast_pos.mpr Nat.card_pos)) (show ((pool q)ᶜᶜ).Finite by simpa using y)
  intro r m
  refine ⟨(u r m).1,?_⟩
  intro s h E _ _ d
  obtain ⟨pl,w⟩ := ((FrameSource.frames d T q).2.2 r m).2 s h
  refine ⟨pl,?_⟩
  intro v a δ l k
  obtain ⟨_,_,_,b,e,x⟩ := w v a δ l k
  dsimp only
  rw [← e,← x]
  refine ⟨b.ray,?_⟩
  intro _ j
  obtain ⟨h1,h2⟩ := FrameReturn.returns j b (x.symm ▸ f.remove r)
  exact ⟨h1,h2,fun _ => p j b (x.symm ▸ f.remove r)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
