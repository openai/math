module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.Sync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverCore

/-!
# Nonlinear screen solver interface

ADS qscreen. Here are the main results of solving with a body
for the construction of the station: the field and wall response,
controls through recovered readings, and their approximations.
Internal solver results include the actual inner boundary conditions,
stronger geometric estimates on the filling, and the ability to take
more general variations. See also Replay (including the reciprocity
consequences), and the interfaces for solving with bulk forcing.

`PortalTheory` uses `Tidy` (see `TidyTheory`, usable on `BaseDoor`
inputs). For the leading change in wall response we use `wallJ`
which is independent of the pilot (the scale and actual mass enter
explicitly), marks and control signal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ext Wave Wave.Lab Echo

variable [Request] [Design] [Block] [Loom]

structure BodyFill (q : Pilot) (k : ℝ) (P : Plan) (σ : Speed) (p : WallTen) (g : LabTen) : Prop where
  fit : FitG σ gate g
  radialCollar (θ x) (hx : x ∈ shell gate 1) (hc : P.s.Collar x) : FG.Radial (g θ) x
  clean : Clean σ.ν g
  eqn (θ x) : x ∈ shell (gate + (5 / 2) * ftn * mon q.width) 1 →
    Lab.res σ.ν g θ x = 0
  mom : Lab.mom σ g = p
  drive : P.Signal k (lumen / 2 - c 122 * k) (Lab.drive σ g)

structure ReadingForecast (P : Plan) (g : LabTen) (μ : Marks) (r : Signal → K) : Prop where
  close : ∃ x : KV 2, Price 0 x ∧ μ.pred g x = 0 ∧
    ∀ (κ : Signal), μ.Sync P κ → ∀ (v : ℝ), (∀ t, Price v (κ t)) →
      Price (v + life - c 129 * lumen) (r κ - fore g (μ.step x) κ)

variable [Tidy] [Portal]

/-- Response expansion, compared with driving the regular filling. -/
structure DriveApprox (q : Pilot) (k : ℝ) (s : Strip) (σ : Speed) (p : WallTen) (g : LabTen) : Prop where
  wallJ_price (θ x) : Price (lumen / 2 - c 122 * k) (wallJ s σ p θ x)
  accuracy (θ x) : Price (2 * life - 3 * lumen)
    ((drive σ g - drive σ (regular s σ p) - (ftn * q.mass) • wallJ s σ p) θ x)

structure Grown (q : Pilot) (k : ℝ) (P : Plan) (σ : Speed) (p : WallTen)
    (M : Option Marks) (χ : Signal) : Prop where
  fill : BodyFill q k P σ p (grow q P.s σ p M χ)
  approx : DriveApprox q k P.s σ p (grow q P.s σ p M χ)
  off : χ = 0 → grow q P.s σ p M χ = grow q P.s σ p none 0
  forecast (μ : Marks) : M = some μ →
    ReadingForecast P (regular P.s σ p) μ (reading q P.s σ p μ χ)

structure Growth {X R : Type} [Reps X R]
    (q : Pilot) (F : Family X) (σ : X → Speed) (p : X → WallTen)
    (M : Option Marks) (χ : X → Signal) : Prop where
  joint : JointT (fun x => grow q (F.strip x) (σ x) (p x) M (χ x)) F.dom (shell gate 1)
  drive : F.Signal (lumen / 2 - c 122 * F.k)
    (fun x => Lab.drive (σ x) (grow q (F.strip x) (σ x) (p x) M (χ x)))
  readings {μ : Marks} (hm : M = some μ) {κ : X → Signal} {v : ℝ} :
    UseTone F κ → (∀ x ∈ F.dom, μ.Sync (F.plan x) (κ x) ∧ ∀ t, Price v (κ x t)) →
      F.Item (v - c 122 * F.k)
        (fun x => reading q (F.strip x) (σ x) (p x) μ (χ x) (κ x))

class PortalTheory : Prop where
  grown {q k P σ p M χ} :
    Enabled q k P σ p M χ → Grown q k P σ p M χ

  growth {X R : Type} [Reps X R] {q} {F : Family X} {σ p M χ} :
    UseGrow q F σ p M χ → Growth q F σ p M χ

  reading_linear (q s σ p μ χ) : IsLinearMap K (reading q s σ p μ χ)

  stable {q k P σ p M χ δ} :
    Enabled q k P σ p M χ → P.Signal k (life / 2) δ →
      Enabled q k P σ (p + δ) M χ

  orbit {q k P₁ P₂ σ₁ σ₂ p₁ p₂ M χ r} :
    Enabled q k P₁ σ₁ p₁ M χ → Enabled q k P₂ σ₂ p₂ M χ →
    P₁.s = P₂.s → Lab.Relation σ₁ σ₂ r → AgreeW r p₁ p₂ →
      let g₁ := grow q P₁.s σ₁ p₁ M χ
      let g₂ := grow q P₂.s σ₂ p₂ M χ
      AgreeT r g₁ g₂ (shell gate 1) ∧ AgreeW r (drive σ₁ g₁) (drive σ₂ g₂) ∧
        ∀ μ, M = some μ → reading q P₁.s σ₁ p₁ μ χ = reading q P₂.s σ₂ p₂ μ χ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
