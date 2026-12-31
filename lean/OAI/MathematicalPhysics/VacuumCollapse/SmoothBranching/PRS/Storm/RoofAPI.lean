module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShaped
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardRough

/-!
# Cyclic wave estimates

We work with the complex operators `op` on chambers, with stabilization
by a `FIR`. The desired solves are *exact* for these operators. For the
forward problem we always ask support on the closed ball (periodically).
For the backward problem we only use a low-regularity solve, and ask the
equation on the ball.

* `Rig`: stabilization on a chamber. `inj` and `mor` forward;
  `backSolve` with an extra condition in reverse time.
* `Fort`: all-orders chamber. `solve` and `price` address smooth fields
  (`Player`), all orders here meaning all **ordinary** orders. `win`
  addresses the same chamber at a fixed high order; here *no* extra
  smoothness of the coefficients of the local operator is assumed,
  and inputs and outputs use the full shape gauge (important for passing
  to the nonlinear problem).
* `RoofAPI` is the contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Set Ground WJ Ha Micro Ultra Outward.Exact
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Sender budget through an order. -/
def Sends (b : Budget) (P : Hy ℝ) (d : Hy (FIR I)) (s : ℕ) : Prop :=
  ∀ i : Hy ℕ, d.sender i ≲g[b, Iso s (Icc 0 P)] 1

variable [DecidableEq I]

structure Rig (n : ℕ) (K : Hy ℝ) (back : Bool) (r P : Hy ℝ)
    (L₀ L : Hy (Ground (LC I ℝ))) (R : Hy (V 4 → ℝ))
    (d₀ d : Hy (FIR I)) (α : Hy ℝ) : Prop where
  harbor : Harbor n K back r P L₀ L R
  wire : Wire n r P d₀ d
  rate : Std n α
  nonneg : Ev (0 ≤ α)
  frozen : Ev (freeze back r P L₀ d₀ α)
  one : Ev (Icicle back r P L₀ 1 α)
  high : Ev (Icicle back r P L₀ 32 α)

structure Fort (n : ℕ) (K r P : Hy ℝ)
    (L₀ L : Hy (Ground (LC I ℝ))) (R : Hy (V 4 → ℝ))
    (d₀ d : Hy (FIR I)) (α : Hy ℝ) : Prop
    extends Rig n K false r P L₀ L R d₀ d α where
  raw (j : ℕ) : 1 ≤ j → Ev (Icicle false r P L₀ j 0)
  ice (j : ℕ) : 1 ≤ j → Ev (Icicle false r P L j 0)
  nice (j : ℕ) : Ev (d.Nice P j)

theorem Fort.of {n : ℕ}
    {K r P : Hy ℝ} {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)}
    {d₀ d : Hy (FIR I)} {α : Hy ℝ}
    (hh : Harbor n K false r P L₀ L R) (hw : Wire n r P d₀ d)
    (hs : Std n α) (ha : Ev (0 ≤ α))
    (hf : Ev (freeze false r P L₀ d₀ α))
    (hr : ∀ j : ℕ, 1 ≤ j → Ev (Icicle false r P L₀ j 0))
    (hi : ∀ j : ℕ, 1 ≤ j → Ev (Icicle false r P L j 0))
    (hn : ∀ j : ℕ, Ev (d.Nice P j)) :
    Fort n K r P L₀ L R d₀ d α := by
  have h₁ : Ev (Icicle false r P L₀ 1 0) := by simpa using hr 1 le_rfl
  have h₂ : Ev (Icicle false r P L₀ 32 0) := by simpa using hr 32 (by decide)
  exact ⟨⟨hh, hw, hs, ha, hf, filter_all _ => (¡h₁).mono ¡ha,
    filter_all _ => (¡h₂).mono ¡ha⟩, hr, hi, hn⟩

class RoofAPI : Prop where
  inj {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
      {K r P : Hy ℝ} {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)}
      {d₀ d : Hy (FIR I)} {α : Hy ℝ} :
    Rig n K false r P L₀ L R d₀ d α →
    Ev (∀ {z : ℂ}, Real.exp (α*P) ≤ ‖z‖ →
      ∀ {u : Ground (I → ℂ)}, u.Class 32 univ → u.Per univ → Twist P z u → InBall r u →
        op L (d.toDelay P) u = 0 → u = 0)
  mor {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
      {K r P : Hy ℝ} {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)}
      {d₀ d : Hy (FIR I)} {α : Hy ℝ} {z : Hy ℂ}
      {u f : Hy (Ground (I → ℂ))} :
    Rig n K false r P L₀ L R d₀ d α → Ev (Real.exp (α*P) ≤ ‖z‖) →
    Ev (u.Class 32 univ) → Ev (u.Per univ) → Ev (Twist P z u) → Ev (InBall r u) →
    Ev (f.Class 32 univ) → Ev (op L (d.toDelay P) u = f) →
    zn (cell P) R u.uncurry ≲[Budget.subpow n K] dn (cell P) R f.uncurry
  backSolve {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
      {K r P : Hy ℝ} {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)}
      {d₀ d : Hy (FIR I)} {α : Hy ℝ} {z : Hy ℂ}
      {f : Hy (Ground (I → ℂ))} :
    Rig n K true r P L₀ L R d₀ d α → Ev (Real.exp (α*P) ≤ ‖z‖) →
    (∀ x : Hy (V 4), Ev (sp x ∉ ball r) → 1 ≲[Budget.subpow n K] R x) →
    Ev (Icicle true r P L 32 α) →
    Ev (f.Class 32 univ) → Ev (f.Per univ) → Ev (Twist P z f) →
    ∃ u : Hy (Ground (I → ℂ)), Ev (u.Class 2 univ) ∧ Ev (u.Per univ) ∧ Ev (Twist P z u) ∧
      Ev (∀ t, EqOn (op L (d.toDelay P) u t) (f t) (ball r)) ∧
      zn (cell P) R u.uncurry ≲[Budget.subpow n K] dn (cell P) R f.uncurry
  solve {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
      {K r P : Hy ℝ} {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)}
      {d₀ d : Hy (FIR I)} {α : Hy ℝ} {z : Hy ℂ}
      {f : Hy (Ground (I → ℂ))} :
    Fort n K r P L₀ L R d₀ d α → Ev (Real.exp (α*P) ≤ ‖z‖) →
    (∀ j : ℕ, Ev (L.Class j univ)) →
    Player r P z f →
    ∃ u : Hy (Ground (I → ℂ)), Player r P z u ∧ Ev (op L (d.toDelay P) u = f)
  win {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
      {K r P : Hy ℝ} {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)}
      {d₀ d : Hy (FIR I)} {α : Hy ℝ} {z : Hy ℂ} {b : Budget} {s : ℕ} :
    Fort n K r P L₀ L R d₀ d α → Ev (Real.exp (α*P) ≤ ‖z‖) →
    Budget.subpow n K ≤ b → ‖z‖ ≲[b] 1 →
    100 ≤ s → topA L ≲g[b, shapeR P s] 1 → L ≲g[b, shapeR P (s-1)] 1 →
    Sends b P d (s-1) →
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧ Ev (Win P z r s (op L (d.toDelay P)) C)
  price {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
      {K r P : Hy ℝ} {L₀ L : Hy (Ground (LC I ℝ))} {R : Hy (V 4 → ℝ)}
      {d₀ d : Hy (FIR I)} {α : Hy ℝ} {z : Hy ℂ} {b : Budget} {a : Hy ℝ}
      {u f : Hy (Ground (I → ℂ))} :
    Fort n K r P L₀ L R d₀ d α → Ev (Real.exp (α*P) ≤ ‖z‖) →
    Budget.subpow n K ≤ b → ‖z‖ ≲[b] 1 →
    (∀ j : ℕ, Ev (L.Class j univ)) →
    (∀ j : ℕ, L ≲g[b, Iso j (Icc 0 P)] 1) →
    (∀ j, Sends b P d j) →
    Player r P z u → Player r P z f → Ev (op L (d.toDelay P) u = f) →
    ∀ j : ℕ, f ≲g[b, Iso (j+2) (Icc 0 P)] a → u ≲g[b, Iso j (Icc 0 P)] a
  act {I : Type} [Fintype I] {n : ℕ} {r P : Hy ℝ} {d₀ d : Hy (FIR I)}
      {z : Hy ℂ} {b : Budget} {j : ℕ} {a : Hy ℝ} {u : Hy (Ground (I → ℂ))} :
    Wire n r P d₀ d → Std n P → Ev (1 ≤ P) →
    Budget.level n ≤ b → Ev (1 ≤ ‖z‖) → ‖z‖ ≲[b] 1 →
    (∀ k : ℕ, Ev (d.Nice P k)) → Sends b P d j →
    Ev (u.Class 2 univ) → u ≲g[b, shaped P z r 0] a →
    pairConj (d.toDelay P).actL u ≲g[b, shaped P z r j] a
  sendStd {I : Type} [Fintype I] {n : ℕ} {P : Hy ℝ} {d : Hy (FIR I)}
      {b : Budget} :
    Std n P → Ev (1 ≤ P) → Std n d → (∀ k : ℕ, Ev (d.Nice P k)) →
    Budget.level n ≤ b → ∀ j, Sends b P d j

namespace Wire
export RoofAPI (act)
end Wire

namespace Rig
export RoofAPI (inj mor backSolve)
end Rig

namespace Fort
export RoofAPI (solve win price)
end Fort

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
