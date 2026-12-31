module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUDrumStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq

/-!
# Sensor and actuator evaluation interface

Contract `[StageTheory]`. Also constructors of ready boards from
periodic settings (and periodic feasible allocator input, for
expansion). Here allocator input feasibility need only be supplied
for individual channel keys.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Param Ha EAlg Feas
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

class StageTheory : Prop where
  ready_shrink [Session] {p : Precision} {W : Work} {s : Hy Setup} {T : Hy ℝ} :
    Std YY s → Std YY T → Ev (s.Smooth ⊤) → Ev (∃ pad > 0, s.Timed pad) →
    Ev (s.Periodic T) → EvalSetup (plan p) W s → ReadyBoard p W s.shrink
  ready_expand [Session] {p : Precision} {W : Work} {s : Hy Setup} {T : Hy ℝ}
      {ξ : Var (Slots ℝ)} :
    Std YY s → Std YY T → Ev (s.Smooth ⊤) → Ev (∃ pad > 0, s.Timed pad) →
    Ev (s.Periodic T) → EvalSetup (plan p) W s →
    Here W (s.Valid T ξ) →
    (∀ (n : Hy ℤ) (i : Hy ℕ), Ev ((n, i) ∈ s.cells T) → Comp (plan p) W (ξ n i)) →
    ReadyBoard p W (s.expand ξ)
  env [Session] {p : Precision} {W : Work} {t : Var ℝ} {s : Var Scene} {u : Var U} :
    ReadyBoard p W s → Feed p W t s u →
    ∀ x : Var (V 4), Comp (plan p) W x → (∀ [Point], Active W → Lim (x 0 - t)) →
      Comp (plan p) W ((s.env u).uncurry x)
  denv [Session] {p : Precision} {W : Work} {t : Var ℝ} {s : Var Scene} {u v : Var U} :
    ReadyBoard p W s → Feed p W t s u → DirFeed p W t s v →
    ∀ x : Var (V 4), Comp (plan p) W x → (∀ [Point], Active W → Lim (x 0 - t)) →
      Comp (plan p) W ((s.denv u v).uncurry x)
  output [Session] {p : Precision} {W : Work} {t : Var ℝ} {s : Var Scene} {u : Var U} :
    ReadyBoard p W s → Feed p W t s u →
    ∀ n : Var ℤ, Comp (plan p) W (Int.cast (R := ℝ) n) →
      (∀ [Point], Active W → Lim (n * s.setup.span - t)) →
      ∀ i : Hy ℕ, Comp (plan p) W (s.output u n i)
  readScale [Session] {p : Precision} {W : Work} {t : Var ℝ} {s : Var Scene} {u : Var U} :
    ReadyBoard p W s → Feed p W t s u →
    ∀ n : Var ℤ, Comp (plan p) W (Int.cast (R := ℝ) n) →
      (∀ [Point], Active W → Lim (n * s.setup.span - t)) →
      Comp (plan p) W (s.readScale u n)

export StageTheory (ready_shrink ready_expand)

namespace ReadyBoard
export StageTheory (env denv output readScale)
end ReadyBoard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
