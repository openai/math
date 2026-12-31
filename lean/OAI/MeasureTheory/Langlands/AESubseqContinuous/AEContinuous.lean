module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Sequences

/-!
# AE subsequence continuity

No measurability requirements. Target spaces may vary by evaluation.
-/

@[expose] public section

namespace OAI.MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {U V : Ω → Type*} [∀ ω, TopologicalSpace (U ω)] [∀ ω, TopologicalSpace (V ω)]

/-- Each convergent sequence in X has a subsequence along which the
images converge almost everywhere. -/
def AESubseqContinuous (μ : Measure Ω) (f : X → ∀ ω, U ω) : Prop :=
  ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄, Tendsto u atTop (𝓝 x) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => f (u (φ n)) ω) atTop (𝓝 (f x ω))

namespace AESubseqContinuous

variable {f : X → ∀ ω, U ω} {g : X → ∀ ω, V ω}

theorem precomp (hf : AESubseqContinuous μ f) {p : Y → X} (hp : Continuous p) :
    AESubseqContinuous μ (fun y => f (p y)) :=
  fun _ _ h => hf ((hp.tendsto _).comp h)

theorem map (hf : AESubseqContinuous μ f) {p : ∀ ω, U ω → V ω}
    (hp : ∀ ω, Continuous (p ω)) :
    AESubseqContinuous μ (fun x ω => p ω (f x ω)) := by
  intro x u h
  obtain ⟨φ,hφ,h⟩ := hf h
  exact ⟨φ,hφ,h.mono fun ω h => ((hp ω).tendsto _).comp h⟩

theorem prodMk (hf : AESubseqContinuous μ f) (hg : AESubseqContinuous μ g) :
    AESubseqContinuous μ (fun x ω => (f x ω, g x ω)) := by
  intro x u h
  obtain ⟨φ,hφ,hu⟩ := hf h
  obtain ⟨ψ,hψ,hv⟩ := hg (h.comp hφ.tendsto_atTop)
  exact ⟨_,hφ.comp hψ,(hu.and hv).mono fun ω h =>
    (h.1.comp hψ.tendsto_atTop).prodMk_nhds h.2⟩

theorem isClosed [SequentialSpace X] (hf : AESubseqContinuous μ f)
    {p : ∀ ω, U ω → Prop} (hp : ∀ ω, IsClosed {u | p ω u}) :
    IsClosed {x | ∀ᵐ ω ∂μ, p ω (f x ω)} := by
  apply IsSeqClosed.isClosed
  rintro u x (hu : ∀ n, ∀ᵐ ω ∂μ, _) h
  obtain ⟨φ,-,ht⟩ := hf h
  exact ((ae_all_iff.mpr hu).and ht).mono fun ω h =>
    (hp ω).mem_of_tendsto h.2 (.of_forall fun _ => h.1 _)

end AESubseqContinuous
end OAI.MeasureTheory.Langlands
