module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spoke.FlagsProfit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Singleton
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.Degree.HNMatch

/-! # ReflectionAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory

noncomputable section

variable {R S : Arith} [Coherent R]

section

variable [Coherent S] {p : Passage pointFrame (fun _ => R) S} (a : Spoke p)

private theorem law (fs : a.Flags) :
    (a.tilt fs (some ())).hn.law = (a.tilt fs none).hn.law := by
  apply Degree.profit_eq_iff_law_eq.mp
  funext t
  exact tendsto_nhds_unique tendsto_const_nhds (a.tendsto_profit fs t)

private theorem slope :
    (a.side (some ())).slope = (a.side none).slope := by
  have h := law a []
  simpa only [Spoke.tilt, Spoke.flags, Step.Stage.send, List.map_nil, Bundle.tilt_nil] using h

private def Sp {m : Map R S} (h : m.Strong) (A : R.Bundle) :=
  Spoke.of ((m.diagonal h S.reg_of_coherent).bridge A)

private theorem onto {m : Map R S} (h : m.Strong) (A : R.Bundle) :
    (Sp h A).Onto (some ()) := by
  intro y
  exact ⟨(Sp h A).stitch (fun _ => y) (m.g.sub y),
    (m.diagonal h S.reg_of_coherent).cut A y,rfl⟩

end

private theorem cmp [Compatible S] {m : Map R S} (h : m.Strong) : Compatible R := by
  refine Compatible.of_convolution fun A B => ?_
  let a := Sp h A
  let b := Sp h B
  change ((a.tensor b).side (some ())).slope =
    (a.side (some ())).slope ∗ (b.side (some ())).slope
  rw [slope, slope, slope]
  exact Compatible.convolution (m.bundle A) (m.bundle B)

private theorem amb [Complete R] [Ambient S] {m : Map R S} (h : m.Strong) : Ambient R := by
  refine Ambient.of_tiltConvolution fun A B fs gs hs l hf hg => ?_
  let a := Sp h A
  let b := Sp h B
  obtain ⟨x,y,z,rfl,rfl,rfl,H⟩ := a.tensorList b _ (onto h A) (onto h B) l hf hg
  change ((a.tensor b).tilt z (some ())).hn.law =
    (a.tilt x (some ())).hn.law ∗ (b.tilt y (some ())).hn.law
  rw [law, law, law]
  exact Ambient.tiltConvolution (m.bundle A) (m.bundle B) (H none) (a.fin x none) (b.fin y none)

end

public theorem ReflectionAPI.proved : ReflectionAPI where
  compatible := cmp
  ambient := amb

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
