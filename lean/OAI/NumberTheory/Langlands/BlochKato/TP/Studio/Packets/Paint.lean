module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Dye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LensBase
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.HyperBase

/-!
# Concrete Fabric constructor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets

open Lens DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

variable (P : Packets K) (b : ℕ → ℝ) (X : Paint K → Submodule R M)

/-- Concrete Fabric constructor from a family of submodules on null twists.
Only uses the values of `X` at `High` twists; the ambient is always `Lens.T R M`. -/
abbrev paint : Fabric R (Paint K) :=
  (P.bar b).paint X (baseScore K)

lemma dye_paint : (P.bar b).Dye X (P.paint b X) (baseScore K) (T R M).id :=
  Bar.dye_paint X (P.baseScore_loud b)

variable {X} {N : Type} [AddCommGroup N] [Module R N] {Y : Paint K → Submodule R N}

lemma goes_paint (f : M →ₗ[R] N) (h : ∀ d, P.Null d → X d ≤ (Y d).comap f) :
    (P.paint b X).Goes (P.paint b Y) (Lens.map f) :=
  Bar.goes_paint _ f (fun d hd => h d hd.1)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets
