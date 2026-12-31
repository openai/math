module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Drum
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Linear estimates required in the shrinking chamber

* `Props`: ancillary parameters for the linearizations and inverses
  (global regularization, paraproducts, renewal).
* `Take.real` and `Take.mach`: linearization and para machine.
* `Check`: renewal bounds at a range of high orders.
* `Report`: budgeted estimates, for a family of fields. Besides
  `Check` this includes IVP prices; separate from field regularity
  and geometric hypotheses.

See Hc and He, and for laser estimates Hm.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Branching.Micro SmoothBranching.Micro SmoothBranching.Ultra

variable {θ : Turf}

@[ext]
structure Props where
  γ : ℕ
  n0 : ℕ
  len : ℕ
  n : ℕ
  deriving Inhabited

def Props.cfg (p : Props) : ParaCfg 3 :=
  { stencil := ballStencil, start := p.n0, coarse := true }

def Props.choice (p : Props) : WaveChoice 3 :=
  .para p.cfg p.cfg

def Props.drum (p : Props) (s : Take θ) : Drum :=
  { period := s.P, stencil := ballStencil, n := p.n, len := p.len }

def Take.real (s : Take θ) (p : Props) : Machine SymIx :=
  s.scene.realMach p.γ s.damp s.k s.u

def Take.mach (s : Take θ) (p : Props) : Machine SymIx :=
  s.scene.mach p.γ s.damp s.k p.choice s.u

def checkLevel (θ : Turf) (j : ℝ) : Prop :=
  j = θ.S - 0.12 ∨
    ∃ m ∈ Set.Icc θ.S (θ.S + 1000000 * θ.B), j = m

def checkRate (θ : Turf) : ℝ := -(0.05 / θ.S)

structure CheckB (p : Props) (s : Take θ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  len : 0 < p.len
  ready : Ready p.γ ki s.u
  decay : ∀ j, checkLevel θ j →
    (p.drum s).Decay (s.mach p) shopI j (j - 0.01) (checkRate θ) C
  -- See also Turf.tropical
  tropical :
    let j : ℝ := (θ.S * 98 / 100 : ℕ)
    (p.drum s).Decay (s.mach p) shopI j (j - 0.01) 1.2 C

def Check (p : Props) (s : Take θ) : Prop :=
  ∃ C, CheckB p s C

structure Props.Slow (b : Budget) (p : Hy Props) : Prop where
  γ : ∃ i, Ev (p.γ = i)
  len : ∃ i, Ev (p.len = i)
  scale : p.cfg.scale ≲[b] 1
  high : (2 : ℝ) ^ p.n ≲[b] 1

def priced (b : Budget) (l : Hy (Machine SymIx)) (j : ℝ) : Prop :=
  ∀ a z : Hy ℝ, Ev (a < z) → Ev (l.Aligned a) → z - a ≲ 1 →
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (l.Estimate shopI j a z C)

structure Report (b : Budget) (p : Hy Props) (s : Hy (Take θ)) : Prop where
  slow : Props.Slow b p
  check : ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (CheckB p s C)
  para : ∀ j, 1 ≤ j → priced b (s.mach p) j
  real : ∀ (j r : ℝ), 1 ≤ j → j ≤ r + 1 → ∀ C : Hy ℝ, C ≲[b] 1 →
    Ev ((s.real p).Regular shopI r Set.univ C) →
      priced b (s.real p) j ∧ priced b (s.real p).free j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
