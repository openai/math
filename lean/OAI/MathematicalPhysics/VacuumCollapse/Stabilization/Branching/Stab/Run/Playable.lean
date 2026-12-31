module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Canon
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Outputs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run

/-!
# Calibration rank

The twist test and surjectivity test at periodic station candidates
(Hc7; Xm). We work on the paired chambers for allocator and marker
tests, and directly at the seam for the circle test. Page controls in
all of these tests belong to the built-in class.

These pure rank conditions are used together with regularity and
playback hypotheses on the station data.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab
open Branching.EAlg SmoothBranching.EAlg

variable {θ : Turf}
local notation "Field₁" => Ground (Ten ℝ)

/-- E side of a paired variation. -/
structure Eastward (s : Run θ) (du dv : Field₁) (dξ : Ha.Slots ℝ) : Prop where
  smooth : (Ground.Iso (θ.xt / 20) Set.univ).mem dv
  per : dv.Per Set.univ
  canon : ∀ t, Ha.canonE s.cap (dv t) = dv t
  variation : Ha.Variation s.east s.xi s.cap s.u s.v du dv dξ

variable [Tracks]

/-- A paired play with a built-in tape. -/
structure Hit (s : Run θ) (c : Cmd) (e : Entry) (g : Song θ) (dv : Field₁) : Prop where
  tape : Page.Built θ e.1
  valid : s.east.Valid s.P e.2.1
  knobs : ∀ k, k ∉ c.adjust → e.2.2 k = 0
  loop : s.Loop e.1 g
  periodic : Function.Periodic dv s.P
  east : s.Eastward g.u dv e.2.1

/-- A paired twisted play with a built-in tape. The twist `z` is measured
in I time; thus it is inverted on the E side. -/
structure Sustained (s : Run θ) (z : ℂ) (p : Cx Page) (g : Cx (Song θ)) (dv : Cx Field₁)
    (dξ : Cx (Ha.Slots ℝ)) : Prop where
  tape : ∀ w, Page.Built θ (p w)
  valid : s.east.ValidTwist s.P z⁻¹ dξ
  wind : s.Wind z p g
  shift : ∀ w t, dv w (t + s.P) = dv (w * z⁻¹) t
  east : ∀ w, s.Eastward (g w).u (dv w) (dξ w)

/-- Periodic rank, simultaneously for the detunings and the remaining outputs. -/
def Joint (s : Run θ) (c : Cmd) : Prop :=
  ∀ (a : c.job.c.nodes → ℝ) (b : Meter → ℝ), ∃ e g dv, s.Hit c e g dv ∧
    s.dtune c.rack g.u = a ∧
    ∀ i ∈ s.board c, s.doutputs c g.u dv e.2.1 e.2.2 i = b i

def PlaysOut (s : Run θ) (dv : Cx Field₁) (dξ : Cx (Ha.Slots ℝ)) (b : ℤ × ℕ → ℂ) : Prop :=
  ∀ w, ∀ i ∈ s.east.cells s.P, (s.east.expand (dξ w)).output (dv w) i.1 i.2 = (w * b i).re

/-- Rank for the allocator outputs with twist `z`. -/
def Sweeps (s : Run θ) (z : ℂ) : Prop :=
  ∀ b, ∃ p g dv dξ, s.Sustained z p g dv dξ ∧ s.PlaysOut dv dξ b

structure Playable (s : Run θ) (c : Cmd) : Prop where
  circle : s.Circle
  joint : s.Joint c
  span : ∀ z : ℂ, ‖z‖ = 1 → s.Sweeps z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run
