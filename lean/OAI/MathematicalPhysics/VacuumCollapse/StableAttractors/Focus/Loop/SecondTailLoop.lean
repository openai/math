module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailCalyx

/-!
# Annulus estimate

Interface for the bootstrap in the H6 step of K8 ([V]).
See `LoopAPI`. One auxiliary real
parameter (cost 1; through one parameter derivative).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Loop

set_option autoImplicit false

noncomputable section

@[expose] public section

open Set Filter Topology ER Wedge Cyl

variable {c : Source.Config}

variable (j : Job c) (L : Scale)
local notation "M" => Mask.limit 1

def bonus (c : Source.Config) : ℝ := c.α / 10

/-- Local residual operator in the pose. -/
def F (b : Chord c) : TenF := (b.desk j).F (b.play j).G

/-- Add the cusp and a remainder to the regular background (AT components). -/
def add (b : Chord c) (H : TenF) : Chord c := (b.metric + b.cusp j + H, b.2)

/-- Change in F. -/
def wave (b : Chord c) (H : TenF) : TenF :=
  F j (add j b H) - F j b

/-- Regular background and profile. Includes closeness to base of ray readings
(`track`; used to control transport growth). -/
structure LoopData (b : ℋ (ℝ → Chord c)) : Prop where
  metric (x : ℋ (X 4)) (_ : Cv (X.tail x) focus) :
    L.g.Sym ⊤ (fun z => (b z.1).metric z.2) (0, x) 1 1 (M).left
  metric_slice (x : ℋ (X 4)) (_ : Cv (X.tail x) focus) :
    ordinary.Sym ⊤ (b 0).metric x 1 1
  slots (t : ℋ ℝ) :
    L.g.Sym ⊤ (fun z => (b z.1).slots z.2) (0, t) 1 1 (M).left
  slots_slice (t : ℋ ℝ) : ordinary.Sym ⊤ (b 0).slots t 1 1
  pose (t : ℋ ℝ) : ordinary.Safe {z | Source.Pose.Valid z} ((b 0).slots t).pose
  temporal (t : ℋ ℝ) :
    ordinary.Safe {z | Temporal (unpack z)} (((b 0).play j).G (X.cons t focus))
  velocity (t : ℋ ℝ) : Ev (∀ᶠ z : ℝ × ℝ in 𝓝 (0, t),
    HasDerivAt (b z.1).slots (((b z.1).play j).velocity z.2) z.2)
  track (t : ℋ ℝ) :
    Cv ((b 0).slots t - j.base.slots t) 0 ∧
    Cv (tape 1 ((b 0).play j).g (((b 0).play j).ray t) -
      tape 1 j.base.g (j.base.ray t)) 0 ∧
    Cv (tape 1 j.base.par.base.data (((b 0).play j).ray t) -
      tape 1 j.base.par.base.data (j.base.ray t)) 0
  profile (y : ℋ (X 3)) :
    L.g.Sym ⊤ (fun z => (b z.1).profile z.2) (0, y) 1 1 (M).left
  box : Ev (∀ᶠ y in 𝓝 (0 : ℝ), tsupport (b y).profile ⊆ j.box)

/-- Cold and inverse-moderate. -/
structure In (x : ℋ (X 4)) : Prop where
  strip : Ev (x ∈ j.D.strip ∩ j.D.punct)
  cold : ¬ L.g.Dom (1 : ℋ ℝ) (j.ρ x)
  moderate : ¬ L.Negl (j.ρ x)

/-- Test remainder (or operator) on annulus. -/
abbrev High (x : ℋ (X 4)) (H : ℋ (ℝ → TenF)) (α : ℝ) :=
  L.g.Sym ⊤ (Function.uncurry H) (0, x) (Sum.elim 1 (j.cost x)) (j.ρ x ^ α) (M).left

/-- Zero below, start at lower order, operator error high. -/
structure Starts (b : ℋ (ℝ → Chord c)) (H : ℋ (ℝ → TenF)) : Prop where
  below (x : ℋ (X 4)) (_ : Cv (X.tail x) focus)
      (_ : Ev (x ∈ j.D.punct ∧ j.D.v x ≤ j.D.lo (j.D.θ x))) :
    L.g.Sym ⊤ (Function.uncurry H) (0, x) 1 0 (M).left
  order (x : ℋ (X 4)) (_ : In j L x) :
    High j L x H (j.m + bonus c)
  error (x : ℋ (X 4)) (_ : In j L x) :
    High j L x (fun y => wave j (b y) (H y)) (Tail.order c)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Loop
