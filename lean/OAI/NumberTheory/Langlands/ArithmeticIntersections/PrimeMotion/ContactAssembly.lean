module

public import OAI.NumberTheory.Langlands.PrepAssembly
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Twins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.Post
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Weighs.BraidLaw
public import OAI.NumberTheory.Langlands.BraidProject
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel

public section
namespace OAI.NumberTheory.Langlands

open FundamentalCurve ArithmeticIntersections Arith Tape.Label Filter

variable {B : Base} [B.Valid] {G : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  {m : PrimeMotion B.P G}

namespace ArithmeticIntersections.PrimeMotion

omit [B.Valid] in
theorem IsLevel.voice (h : m.IsLevel) : m.Voice :=
  ⟨_,h.hasWitness⟩

variable [HaveTiltTrick] [HaveTapeTransfer] [ModesTheory.{0}] [WaveTheory.{0}]

private theorem reeds (g : m.Voice)
    {J : Type} [Group J] [TopologicalSpace J] [MeasurableSpace J] [BorelSpace J]
    [IsCompactLie J] {n : PrimeMotion B.P J} {f : G →ₜ* J} (hf : Function.Surjective f)
    (h : m.Transition n (TimeGroup.map f)) :
    ∃ L, ∃ t : Tape B.P L, ∃ l : t.Label G, ∃ k, Reeds m n f l k := by
  obtain ⟨_,_,l,w,p⟩ := g
  refine ⟨_,_,l,l.post f,p.speaks w,⟨w,_,p.quotient_full f hf w,?_⟩,
    fun A => (p.label.regular_post p.tape f hf A).mp, fun _ _ =>
      p.label.kernel_post p.tape f hf _ _⟩
  filter_upwards [h.event] with q hq
  funext e
  exact congrArg Prod.snd (hq e)

variable [Jet.SetupAPI] [SlotsAPI] [HaveTapeSource] [FocusSlopeAPI]
  [Jet.DegreeAPI] [KernelAPI] [RectangleTheory] [DiffusionTheory]

theorem Voice.foundry (g : m.Voice) : m.Foundry where
  speaks := by
    obtain ⟨_,_,_,w,p⟩ := g
    exact ⟨_,_,_,p.speaks w⟩
  mechanics := Speaks.mechanic
  twins h := by
    obtain ⟨_,p,-⟩ := h.phase
    exact h.mechanic.twins (p.aperture h.mechanic) (h.mechanic.toll g h) g.finite
  transposes h e := by
    obtain ⟨_,p,q⟩ := h.common e
    exact h.mechanic.transpose e.mechanic p.jetSetup h.full q.jetSetup
  finite := g.finite
  reflect b _ := g.reflect b

variable [SlopeTensor B.R] [TotalOnKit B.R] [FormComplete B.R]

theorem Voice.testimony (g : m.Voice) (fills : B.R.FillsReplicas) : Testimony m := by
  have f := g.foundry
  have ideal := f.ideal fills
  refine ⟨f,ideal,fun h => Weighs.braid ?_ f⟩
  exact ⟨h.mechanic,h.mechanic.toll g h,g.finite,ideal,h,h.mechanic.toBraidPrep.charts⟩

theorem IsLevel.contact (h : m.IsLevel) (fills : B.R.FillsReplicas) : ContactLaw m :=
  (h.voice.testimony fills).contact fun hn _ hf ht =>
    ⟨hn.voice.testimony fills,reeds h.voice hf ht⟩

end ArithmeticIntersections.PrimeMotion
end OAI.NumberTheory.Langlands
