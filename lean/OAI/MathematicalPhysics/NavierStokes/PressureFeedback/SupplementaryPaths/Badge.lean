module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.LaunchedEulerMotion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Leg badge for a whole stage

Motion comparisons require pitching; the local solver requires a
different pitch warrant. The badge is meant to unify these tests with
slow caps at fixed prices sufficient for every leg. Interface lets
one launch at any prefix at the stage prices and apply both the
matcher and the service.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.SupplementaryPaths

open WaveMatch MovingDomain Analysis.AsymptoticField Set NonlinearStack
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

/-!
## Pitch tests for Match

Each stage may use one oscillator system across very many solves.
Its Banner has a matching ticket if its angles pass the sloped
pitch test, at **all** frequencies supported by the angular bandwidths
(even through zones where subsequent amplitudes can only use a much
narrower set). Also the angle lifts through boxes, not just at each point.

On boxes of the matching scales: horizontal rate H, vertical rate d².
Here d is the lowest gate depth for which the claim is needed.
-/

/-- A pitch ticket for use at neighboring launches. -/
structure Ticket (b : Banner I J) (d H : ℝ) : Prop where
  boxes {x} : x ∈ b.W → box d H x ⊆ b.W
  lift (k) {x} : x ∈ b.W → b.Lift k (box d H x)
  pitch : ∃ M, ∀ x ∈ b.W, ∀ m : I → 𝓡, (∀ k, m k ∈ cInt) → (∀ k, ‖m k‖ ≤ ‖b.da k‖) →
    OkSlope d H M (box d H x) (fun p => ∑ k, m k • b.grad k p)

/-! ## The unified badge -/

open LayerMatching Real

/-- Fixed across legs. Valuation units, except g, p logarithmic.
`S` matching region, `K` raw launch support through the stage. -/
structure Badge where
  d : ℝ
  H : ℝ
  g : ℝ
  p : ℝ
  S : Set AsymptoticVector3
  K : Set AsymptoticVector3

namespace Badge
variable (z : Badge) (b : Banner I J)

abbrev Base := Ground z.K z.d z.H (exp z.p)

/-- Numerical matching requirements and label patches. -/
structure Costs [Params] : Prop where
  ad : addr ≤ z.d
  ah : addr ≤ z.H
  gp : 0 < z.g
  p : 0 < z.p
  hd : z.H ≤ z.d ^ 2
  horiz : z.H ≤ exp z.p
  room : (exp z.p) ^ 2 ≤ z.d / tariff
  inset : MovingDomain.Inset z.S z.K

/-- Stage comparison and local-solver tests at once. -/
structure Ready [Params] : Prop extends z.Costs where
  sub : b.W ⊆ z.S
  core : b.core ⊆ z.K
  horiz_eq (i) : i ≠ 2 → ‖b.dx i‖ = z.H
  vert : ‖b.dx 2‖ ≤ z.d ^ 2
  warrant : ∃ D, D ≤ z.d ∧ Warrant b D z.g z.p
  ticket : Ticket b z.d z.H

/-- Static stage issuance. -/
structure Issue (j : Node J) (c : LayerMatching.Cast I J) : Prop where
  base : z.Base c.π
  loud : b.Loud c.m j (exp z.p)

/-- Leg estate meeting the stage. -/
structure Leg (E : Estate) : Prop where
  domain : z.S ⊆ E.Ω
  core : z.K ⊆ E.K
  horiz (i) : i ≠ 2 → ‖E.dx i‖ = z.H
  vert : z.d ^ 2 ≤ ‖E.dx 2‖
  depth : z.d ≤ E.d
  g : E.g = z.g
  p : E.p = z.p

/-! ## Into matching and service -/

variable {z b} {E : Estate}

theorem Leg.rates (h : z.Leg E) (i) : tariffRate z.d z.H i ≤ ‖E.dx i‖ := by
  unfold tariffRate
  split
  · next e => exact e.symm ▸ h.vert
  · next e => exact (h.horiz i e).ge

variable [Params]

omit [DecidableEq I] in
theorem Ready.rates (h : z.Ready b) (i) : ‖b.dx i‖ ≤ tariffRate z.d z.H i := by
  unfold tariffRate
  split
  · next e => exact e.symm ▸ h.vert
  · next e => exact (h.horiz_eq i e).le

theorem Costs.d_pos (h : z.Costs) : 0 < z.d := (exp_pos _).trans_le h.ad
theorem Costs.H_pos (h : z.Costs) : 0 < z.H := (exp_pos _).trans_le h.ah

theorem Costs.price (h : z.Costs) : exp z.p * z.H ≤ (exp z.p) ^ 2 :=
  (mul_le_mul_of_nonneg_left h.horiz (exp_pos _).le).trans (sq _).symm.le

theorem Costs.pattern (h : z.Costs) {P} (g : z.Base P) : Pattern z.S z.d P :=
  g.pattern h.inset h.ad h.ah h.hd (h.price.trans h.room)

theorem Costs.seed (h : z.Costs) (l : z.Leg E) {P} (g : z.Base P) :
    E.Seed P where
  reg := g.reg.mono (subset_univ _)
  inside _ _ e := l.core (g.supp e)
  jet x _ := by
    rw [l.p]
    exact (g.jet x).mono_set (fun _ => cap_widths h.d_pos h.H_pos l.rates)

omit [DecidableEq I] in
theorem Ready.pass (h : z.Ready b) (l : z.Leg E) : Pass b E where
  sub := h.sub.trans l.domain
  support := h.core.trans l.core
  rates i := (h.rates i).trans (l.rates i)
  horiz i e := (l.horiz i e).trans (h.horiz_eq i e).symm
  warrant := by
    obtain ⟨D, d, w⟩ := h.warrant
    exact ⟨D, d.trans l.depth, l.g.symm ▸ l.p.symm ▸ w⟩

variable {j : Node J} {c : LayerMatching.Cast I J}

theorem Costs.valid (h : z.Costs) (l : z.Leg E) (i : z.Issue b j c) : Valid E b j c where
  seed := h.seed l i.base
  loud := by rw [l.p]; exact i.loud

end Badge

variable (z : Badge) (b : Banner I J) (j : Node J) (c : LayerMatching.Cast I J)

/-- Matching through issued launches (see `Ready.clear` in Certify).
`holds`: wherever we cover base spin and core, we cover launch spin. -/
structure Badge.Clear [Params] (ξ : I → 𝓡) : Prop where
  pattern : Pattern z.S z.d (potential b j c ξ)
  cost (x) : ‖WaveMatch.spin (potential b j c ξ) x‖ ≤ (exp z.p) ^ 2
  holds {Ω} : b.core ⊆ Ω → Holds Ω c.π → Holds Ω (potential b j c ξ)

end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes
