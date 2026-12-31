module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Studio

/-! Fees tested on lists of real probes at a common phase.
The aggregate is linear in the sum of their rank-one matrices, computed in the mode algebra.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle Var

/-- Common-phase test, requested charge the sum of that for each probe. -/
structure Ticket (M : ModeAlg) (w : Tree) where
  p : Phase M w
  probes : List (w.channel → ℝ)

variable {M : ModeAlg} {w : Tree}

namespace Ticket

/-- The corresponding matrix in the mode algebra. -/
def point (t : Ticket M w) : M.Sq w.channel :=
  (t.probes.map fun x => M.square (Phase.probe t.p x)).sum

/-- The corresponding positive energy test (rank-one sum). Dummy sector 1
has been factored out in the Studio. -/
def test (t : Ticket M w) : Entangle.Test w.channel :=
  (t.probes.map fun x => Entangle.probe 0 x).sum

/-- Centered Studio charge. Only used on regular cuts. -/
def degree {C : Ac} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
    {X : C} (s : Studio M X) (t : Ticket M w) (c : Col)
    (K : Sb (c.eval (w.eval X))) : ℝ :=
  (s.d w c t.p).deg K t.test

/-- One-probe test. -/
def hit (p : Phase M w) (x : w.channel → ℝ) : Ticket M w := ⟨p,[x]⟩

/-- Positive mixtures at a common phase. -/
def blend (p : Phase M w) (xs ys : List (w.channel → ℝ)) (r : ℝ) : Ticket M w :=
  ⟨p, xs ++ ys.map (√r • ·)⟩

end Ticket

/-- Price factors through a linear functional. This submodule will contain
all the charge tables we encounter. -/
def Currency (M : ModeAlg) (w : Tree) : Submodule ℝ (Ticket M w → ℝ) :=
  LinearMap.range ((LinearMap.pi fun t => LinearMap.flip LinearMap.id (Ticket.point t)) :
    (M.Sq w.channel →ₗ[ℝ] ℝ) →ₗ[ℝ] Ticket M w → ℝ)

/-- Probes making a full-rank test. -/
def Rich {ι : Type} (xs : List (ι → ℝ)) : Prop :=
  Submodule.span ℝ {x | x ∈ xs} = ⊤

/-- Elementary shear opportunity: `xs'` is `xs` translated by probes
already in the span of `ys`. -/
def Slide {ι : Type} (xs ys xs' : List (ι → ℝ)) : Prop :=
  xs.Forall₂ (fun x z => z - x ∈ Submodule.span ℝ {y | y ∈ ys}) xs'

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
