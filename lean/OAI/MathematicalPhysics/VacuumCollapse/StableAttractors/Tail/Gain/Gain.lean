module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.CoreDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSym

/-!
# Wedge tail spatial gain: hypotheses

Abstract upgrade used in [V] H3 and variants. We work directly with
the Eulerian solution rather than remainder + explicit tail dynamics.
Only need spatial bounds on the explicit tail terms.

Main results: `Setup.nonlinear` and `Setup.linear` in `GainAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Gain

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Wave HFMax

variable {ι : Type} [Fintype ι]

/-- Position and velocity. -/
def pair (h : HFMax.Field ι) (t : ℝ) (x : X 3) : Pair ι ℝ :=
  (slice h t x, slice (pd 0 h) t x)

local notation "Zone" => Set (X 4)

/-- Bounds for spatial derivatives on all slice interiors, with given
size and per-letter cost. -/
def Bounds (G : Gauge) (D : ℋ Zone) (I : ℋ (Set ℝ)) (k : ℕ∞)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (ℝ → X 3 → E)) (L w : ℋ (ℝ → ℝ)) : Prop :=
  ∀ t : ℋ ℝ, Ev (t ∈ I) → ∀ x : ℋ (X 3), Ev (x ∈ interior (cross D t)) →
    G.Sym k (f t) x (fun _ => L t) (w t)

variable [DecidableEq ι]
local notation "Fld" => HFMax.Field ι

/-- Common hypotheses for tail upgrade.

`k` approximates the critical transport threshold: we assume already
past threshold in spatial bounds for a subtracted remainder. `split`
gives the tail part `T`; remainder pair has bounds through order k+100
with no per-letter cost. The same is asked of `T` only through order `n`.
`L` spatial derivative cost (e.g., inverse depth); `w` amplitude envelope.
`I` closed past interval of times (via `BareAt`).
`A` equation linearization, `h` actual field, `f` forcing. -/
structure Setup (G : Gauge) (k n : ℕ) (κ : ℝ) (D : ℋ Zone) (I : ℋ (Set ℝ))
    (A : ℋ (LinearEq ι)) (h f : ℋ Fld) (L w : ℋ (ℝ → ℝ)) : Prop where
  large : 2000 ≤ k
  range : 2*k ≤ 3*n ∧ n ≤ k
  pos : 0 < κ
  bare : ∃ M : ℝ, Ev (BareAt D I A M)
  cones : ∃ δ > (0 : ℝ), Ev (Aug.HCones D δ)
  ref : ∃ R : LinearEq ι, TracksThrough D I A R ∧
    ∀ j : ℕ, k + 50 ≤ j → UpperRate R j ((k + 10 - (j : ℝ)) * κ)
  cost : Envelope G κ I L
  cost_large : Ev (∀ t ∈ I, 1 ≤ L t)
  size : Envelope G κ I w
  smooth : Ev (COn 10 h (through D I))
  split : ∃ T : ℋ (ℝ → X 3 → Pair ι ℝ),
    Bounds G D I n T 1 w ∧
    Bounds G D I ⊤ T L w ∧
    Bounds G D I (k+100) (pair h - T) 1 w
  source : ∃ N : ℕ, Bounds G D I ⊤ (slice f) L (w * L ^ N)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Gain
