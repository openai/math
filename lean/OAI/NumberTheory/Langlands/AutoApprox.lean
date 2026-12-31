module

public import OAI.NumberTheory.Langlands.HilbRep.ASmooth
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Adelic smooth approximate identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL

open scoped InnerProductSpace ComplexConjugate

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

/-- Shrinking compactly supported smoothing probability measures.
At finite places one can simply project to the principal level. -/
structure AutoApprox where
  μ : ℕ → Measure G
  probability (i) : IsProbabilityMeasure (μ i)
  K : ℕ → Set G
  compact (i) : IsCompact (K i)
  ae_mem (i) : ∀ᵐ g ∂μ i, g ∈ K i
  shrinks (U) (hU : U ∈ 𝓝 (1 : G)) : ∀ᶠ i in atTop, K i ⊆ U
  finite_mem {i g} (hg : g ∈ K i) : (MGL.finite g : G) ∈ levelK n F 1
  m : ℕ → ℕ
  m_pos (i) : 0 < m i
  op (π : HilbRep G) (i : ℕ) : π →L[ℂ] π.ASmooth
  aVal_op (π : HilbRep G) (i x) : π.aVal (op π i x) = ∫ g, π.ρ g x ∂μ i
  mem (π i x) : op π i x ∈ π.aLevel (m i)
  preserves_fixed (π : HilbRep G) (i) {x : π} {d : ℕ}
    (hx : ∀ k ∈ levelK n F d, π.ρ k x = x) : op π i x ∈ π.aLevel d
  tendsto (π : HilbRep G) (x : π) :
    Tendsto (fun i => π.aVal (op π i x)) atTop (𝓝 x)
  tendsto_smooth (π : HilbRep G) (v : π.ASmooth) :
    Tendsto (fun i => op π i (π.aVal v)) atTop (𝓝 v)

class HaveAutoApprox : Prop where
  exists_data (n : ℕ) (F : Type) [Field F] [NumberField F] : Nonempty (AutoApprox n F)

attribute [instance] AutoApprox.probability

variable {n F}

lemma AutoApprox.preserves (S : AutoApprox n F)
    (π : HilbRep G) (i) {v : π.ASmooth} {d : ℕ} (hv : v ∈ π.aLevel d) :
    S.op π i (π.aVal v) ∈ π.aLevel d :=
  S.preserves_fixed π i (π.mem_aLevel.mp hv)

lemma HilbRep.denseRange_aVal [HaveAutoApprox] (π : HilbRep G) :
    DenseRange π.aVal := by
  obtain ⟨s⟩ := HaveAutoApprox.exists_data n F
  intro x
  exact mem_closure_of_tendsto (s.tendsto π x)
    (Eventually.of_forall fun i => Set.mem_range_self _)

end OAI.NumberTheory.Langlands
