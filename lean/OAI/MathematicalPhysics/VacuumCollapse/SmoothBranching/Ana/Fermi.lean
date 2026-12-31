module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Red

/-!
# Computable cylinder

Claim including the chart in Ia3.4 (Im3). Conventions as for `Ana.Red`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff

variable {N : Mfd 4}

/-- Cylinder for the chart, including an open collar on the past side. -/
def fermiTube (d : ℝ) : Set (V 4) := {y | -d < y 0 ∧ ‖sp y‖ < 1}

/-- Chart with entire launched ray and computable metric jet through
order two (the order needed for Jacobi fields). We specify the chart
by the map in the coordinates→spacetime direction: injective,
smooth and with nonsingular differential (hence diffeomorphism to
an open image). q=0 is the data slice, identified by an explicit translation
and scaling; the ray is given by its log clock q ≥ 0. -/
structure TubeChart (g : Lor N) (M : Set N) (σ : V 3 → N) (x v : V 3)
    (L d r : ℝ) (F : V 4 → N) : Prop where
  collar : 0 < d
  scale : 0 < r
  maps : MapsTo F (fermiTube d) M
  inj : InjOn F (fermiTube d)
  smooth : CdOn (flat 4) N ∞ F (fermiTube d)
  det : ∀ y ∈ fermiTube d, (jac (flat 4) N F y).det ≠ 0
  initial : ∀ y ∈ fermiTube d, F y ∈ range σ ↔ y 0 = 0
  seam : ∀ z : V 3, ‖z‖ < 1 → F (tx 0 z) = σ (x + r • z)
  axis : ∀ q : ℝ, 0 ≤ q →
    F (tx q 0) = (g.flow M (launch g σ x v) (L - L * Real.exp (-q))).base
  ed : Eff d
  er : Eff r
  jet : Eff (fun (l : {l : List (Fin 4) // l.length ≤ 2}) (y : fermiTube d) =>
    pds l.1 (g.first (flat 4) F) y)
  /-- q-slices are spacelike. -/
  spatial : ∀ y ∈ fermiTube d, ∀ w : V 3, w ≠ 0 →
    0 < bil (g.first (flat 4) F y) (tx 0 w) (tx 0 w)
  /-- Coordinates of parallel translates of initial spatial vectors
      (in particular, of the computable initial orthonormal screens)
      are explicit via a computable scale function. -/
  parallel : ∃ b : ℝ → ℝ, Eff b ∧ b 0 * r = 1 ∧
    ∀ w : V 3, N.ParallelOn g.mat (fun q => F (tx q 0))
      (fun q => jac (flat 4) N F (tx q 0) *ᵥ tx 0 (b q • w)) (Ioi (-d))

/-- In addition to `RedComputable`, for the launches there we have the
computable chart assertion. -/
structure FermiComputable (g : Lor N) (M : Set N) (σ : V 3 → N) (γ : ℝ → Tangent N) : Prop where
  toRed : RedComputable g M σ γ
  chart : Eff (g.data σ) →
    ∀ (x v : V 3) (L : ℝ),
      g.FinalNull M (launch g σ x v) L → g.SameTail M (launch g σ x v) L γ →
      ∃ d r F, TubeChart g M σ x v L d r F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
