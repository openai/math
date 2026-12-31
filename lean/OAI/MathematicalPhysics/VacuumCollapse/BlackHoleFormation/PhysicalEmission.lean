module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline

/-!
# Emitter criterion and invariance
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
open Set Filter
open scoped Topology
open SmoothBranching

variable {M : Mfd 4}

/-- Two emitters as in `Lor.IsEmitter`, hence geodesics ending after finite affine
parameter, true unit timelike, false null. Tipler strength via Jacobi volume collapse;
Kretschmann blowup in both signs at the singular end. -/
structure Emission (g : Lor M) (U : Set M) (a : Bool → ℝ)
    (γ : Bool → ℝ → Tangent M) : Prop where
  emits : ∀ d, g.IsEmitter U false d (a d) (γ d)
  high : ∀ d (K : ℝ), ∃ᶠ t in 𝓝[<] (0 : ℝ), K < g.kretsch (γ d t).base
  low : ∀ d (K : ℝ), ∃ᶠ t in 𝓝[<] (0 : ℝ), g.kretsch (γ d t).base < K

lemma Emission.mono {g : Lor M} {U W : Set M} {a γ}
    (h : Emission g U a γ) (hm : ∀ d, ∀ t ∈ Ioo (a d) 0, (γ d t).base ∈ W) :
    Emission g W a γ :=
  ⟨fun d => { h.emits d with mem := hm d }, h.high, h.low⟩

namespace Physical

class EmissionAPI : Prop where
  map {M N : Mfd 4} {g : Lor M} {h : Lor N} {U W a γ f} :
    Emission g U a γ → g.Regular 2 U → h.Regular 2 W → g.IsoEmb h 2 U W f →
      Emission h W a (fun d => tangentMap M N f ∘ γ d)

end Physical

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
