module

public import OAI.NumberTheory.Langlands.Digit.Moves

/-!
# A cost continuity criterion
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open BLine Study Filter Set Topology
open Digit

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)

/-- Cost of a presentation has limit over each curve point. -/
def Tender (S : Study K) (V : Set (BLine K)) : Prop :=
  ∀ {D : Type} [AddCommGroup D] [Finite D] [PPower p D] {U : K → DShell p D},
    PresentedOn S V U → ∀ x ∈ V,
    ∃ c, Tendsto (fun z ↦ (physical p D).cost (U z)) x.cn (𝓝 c)
