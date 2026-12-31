module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Drum

/-!
# Radial solver at large reciprocal rate

Part of the paired scattering argument (PRS I.C).

On one chart we need the forward solver: start from zero at the center
end, solve through the horizon and out onto the bridge.

On the other chart we need an essentially backward solver with zero
data at the far (bridge) end, to go with center corrections by
spectral theory. We here provide a solution between the bridge end
and horizon, a particular solution on the primary, and a theorem on
upgrading any matched pair to a solution through the horizon.

The estimates are for steering, using trial drums.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Sphere
open scoped Topology FastInstances FastInstances.Normed Tempo

variable {m : ℕ}

namespace Solver

variable (g : Radial) (c : ℝ) (lam : ℂ) (n : ℕ) (b δ : ℝ)

/-- Admissible forcing: nothing near the center end and no gas
forcing until after the horizon collar. No condition at the bridge end `b`. -/
structure Input (F : Force m) : Prop where
  reg : ∀ y ∈ Ioo (-4) b, F.RegAt g n y
  zero : ∀ᶠ y in 𝓝[>] (-4), F.IsAt y 0
  dry : ∀ y ∈ Ioc (-4) (c+δ), ∀ z, 0 < z → F.gas y z = 0

/-- Profile through the horizon. -/
structure Through (F : Force m) (P : Profile m) : Prop where
  reduced : ∀ y ∈ Ioo (-4) b, ReducedAt g lam n F P y
  sealed : Sealed g c n P

/-- Profile up to the horizon from the primary. -/
structure Left (F : Force m) (P : Profile m) (M : State m) (r : BandData m) : Prop where
  reduced : ∀ y ∈ Ioo (-4) c, ReducedAt g lam n F P y
  trace : Trace g c (𝓝[<] c) P M r

/-- Profile up to the horizon from the bridge. -/
structure Right (F : Force m) (P : Profile m) (M : State m) (r : BandData m) : Prop where
  reduced : ∀ y ∈ Ioo c b, ReducedAt g lam n F P y
  trace : Trace g c (𝓝[>] c) P M r

/-- Bounds from the collar out toward `b`. -/
structure Bound {E : Type} [Norm E] (P : Fields E m) (D : ℝ) : Prop where
  state : ∀ y ∈ Ico (c+δ) b, ‖P.state y‖ ≤ D
  gas : ∀ y ∈ Ico (c+δ) b, ∀ z, 0 < z → ‖P.gas y z‖ ≤ D

end Solver

open Solver

structure Solver (g : Radial) (c : ℝ) (lam : ℂ) (n : ℕ) (b δ : ℝ)
    (d : Drum m) (A : ℝ) : Prop where
  good : lam = 0 → d.Good g.q c δ n
  pos : 0 < A
  forward : ∀ F, Input g c n b δ F →
    ∃ P, Through g c lam n b F P ∧ (∀ᶠ y in 𝓝[>] (-4), P.IsAt y 0) ∧
      ((∀ y ∈ Ioc (-4) (c-δ), F.state y = 0) →
        ∀ u D, d.Trial c (c-δ) F.state u D → d.Trial c (c+δ) F.state u D →
          Bound c b δ F D →
          ‖Drum.observe (P.state c) - Drum.strike u‖ ≤ A * D ∧ Bound c b δ P (A * D))
  backRight : ∀ F, Input g c n b δ F → (∀ᶠ y in 𝓝[<] b, F.IsAt y 0) →
    ∃ P M r, Right g c lam n b F P M r ∧ ContDiff ℝ n r ∧
      (∀ᶠ y in 𝓝[<] b, P.IsAt y 0) ∧
      (∀ u D, d.Trial c (c+δ) F.state u D → Bound c b δ F D →
        ‖Drum.observe M - Drum.strike u‖ ≤ A * D)
  particular : ∀ F : Force m, Input g c n b δ F →
    ∃ P M r, Left g c lam n F P M r ∧ ContDiff ℝ n r ∧
      (∀ᶠ y in 𝓝[>] (-4), P.IsAt y 0)
  upgrade : ∀ {F : Force m}, Input g c n b δ F →
    ∀ {P M Q N r}, Left g c lam n F P M r → Right g c lam n b F Q N r →
      M.1 = N.1 → M.2.1 = N.2.1 →
      ∃ R, Through g c lam n b F R ∧ R.state c = N ∧
        (∀ y ∈ Ioo (-4) c, R.IsAt y P) ∧ (∀ y ∈ Ioo c b, R.IsAt y Q)

class SolverAPI : Prop where
  solver {p : Pair} (hp : p.Valid) (i : Bool) (lam : ℂ) (hre : 0 ≤ lam.re)
      (m n : ℕ) (hn : 6 ≤ n) (hs : p.Small i (n+2))
      (b : ℝ) (hc : p.c i < b) (hb : b < p.Y - p.c (!i)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ (d : Drum m) (A : ℝ),
      Solver (p.rad i) (p.c i) lam n b δ d A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
