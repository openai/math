module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneSill
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# Gate normality

Basic properties of a sill chart at its center and close-by.  See
Kit.1–2. We choose the conformal factor to make the coordinates
normal for the cylinder-scale metric (exactly, through first order
of the metric) at their gate. In particular they give the Hessian
identity below: the coordinate functions have zero covariant Hessian
there. This is convenient e.g. for getting desired phase curvature.

The `Normal` predicate only keeps selected consequences needed early:
in particular it doesn't require vanishing conformal-factor gradient
or any conformal accuracy off the gate center.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill

set_option autoImplicit false

/-- Exact first-order structure. -/
structure Normal (s : Sill) (g : X 4 → Mat 4) : Prop where
  temporal : TemporalAt 1 g s.x
  coords : CAt 2 s.coords s.x
  center : s.coords s.x = 0
  omega : s.omega s.x = 1
  frame : Coframe (g s.x) s.coframe
  hess (a i j) : pd i (jac s.coords) s.x a j =
    ∑ b, s.coframe a b * christ g s.x b i j

/-- Uniformly regular normal gate. Center coordinates may be unbounded. -/
structure Solid (s : ℋ Sill) (g : ℋ (X 4 → Mat 4)) : Prop where
  normal : Ev (s.Normal g)
  limit_frame : ∃ g₀ A, Coframe g₀ A ∧ Cv (g s.x) g₀ ∧ Cv s.coframe A
  coords {z : ℋ (X 4)} :
    Cv (z - s.x) 0 → ordinary.Sym ⊤ s.coords z 1 1
  omega {z : ℋ (X 4)} :
    Cv (z - s.x) 0 → ordinary.Sym ⊤ s.omega z 1 1

/-- Comparison of close gates through tuning. -/
structure Close (s t : ℋ Sill) (d : ℋ ℝ) : Prop where
  small : Cv d 0
  time : Ev (s.time = t.time)
  dx : ordinary.Dom (s.x - t.x) d
  coords {z : ℋ (X 4)} : Cv (z - s.x) 0 →
    ordinary.Sym ⊤ (fun y => s.coords y - t.coords y) z 1 d

open Ep (K H)

variable [Epoch]

/-- Quadratic chirp entering the gate label correction is weak. -/
def Weak (c : ℋ Chirp) : Prop :=
  ∀ ⦃y : ℋ (X 3)⦄, ordinary.Dom y 1 →
    ordinary.Sym ⊤ (fun v => K.val⁻¹ * c.eval (H.val • v)) y 1 (K.val ^ (-0.999 : ℝ))

/-- Gate for launching from or arriving at a port. -/
structure Ready (s : ℋ Sill) (g : ℋ (X 4 → Mat 4)) (L : ℋ Label) (c : ℋ Chirp) : Prop
    extends Solid s g where
  slot_range : ∃ C : ℝ, 0 < C ∧ Ev (L.Ok ∧ L.freq ∈ Set.Icc C⁻¹ C)
  weak : Weak c

theorem Ready.ok {s : ℋ Sill} {g : ℋ (X 4 → Mat 4)} {L : ℋ Label} {c : ℋ Chirp}
    (h : Ready s g L c) : Ev L.Ok :=
  h.slot_range.choose_spec.2.mono And.left

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill
