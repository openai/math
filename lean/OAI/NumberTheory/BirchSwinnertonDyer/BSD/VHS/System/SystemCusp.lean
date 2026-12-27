module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp

/-!
Produce cusp data from periodic plots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate
open BSD.Common.TruncPath

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {U : Set ℂ} {a : U}

namespace System
variable (V : System ι a)

/-- The cusp hypotheses on a periodic plot. -/
lemma cusp {f : ℂ → Univ a} {γ : Loop a}
    (hf : ∀ᶠ z in high, PlotAt f z)
    (he : ∀ᶠ z in high, f (z + 1) = γ • f z) :
    Cusp V.w V.BC (V.MC γ) (V.F ∘ f) where
  integral := ⟨_,rfl⟩
  invariant := V.invariant_complex γ
  equivariant := by
    filter_upwards [he] with z hz
    simpa only [Function.comp_apply, hz] using V.equivariant γ (f z)
  regular := hf.mono fun _ => V.goodAt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.System
