module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.RecordExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced

/-!
# Computational hypotheses for sensing

Shared between the two chambers. The sensors can compute messages to
deliver to the actuators, if settings are playable and trial fields are
computationally available at the sensors. We state the hypotheses here;
the results themselves can be found in `StageAPI`.

The equation profiles are standard at the year level; we use fixed
settings, and the magnitudes of these profiles are mild. Their temporal
margins are also useful for evaluation: near a slot boundary where the
exact index is ambiguous, the actuators would give zero anyway.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Ha

open Feas Ultra

/-- Evaluation of paint profiles to working precision. No bias requirement here. -/
structure EvalPaint (P : Plan) (W : Work) (v : Hy Paint) : Prop where
  dell : ∀ ⦃U : Work⦄, U ⊒[P] W →
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (v.dell t x)
  lam : ∀ ⦃U : Work⦄, U ⊒[P] W →
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (v.lam t x)
  send : ∀ ⦃U : Work⦄, U ⊒[P] W →
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (v.send t x)
  recv : ∀ ⦃U : Work⦄, U ⊒[P] W →
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (v.recv t x)

lemma EvalPaint.mono {P : Plan} {W U : Work} {v : Hy Paint}
    (h : EvalPaint P W v) (e : U ⊒[P] W) : EvalPaint P U v where
  dell _ e' := h.dell (e'.trans e)
  lam _ e' := h.lam (e'.trans e)
  send _ e' := h.send (e'.trans e)
  recv _ e' := h.recv (e'.trans e)

end Ha
end

namespace CPU

open Ultra Param Ha EAlg Feas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

/-- Keep just the fixed profiles, forgetting the allocator variables
and calibration bias. -/
def panel (s : Scene) : Scene :=
  ⟨s.setup, { s.paint with bias := 0 }, 0⟩

/-- We use standard profiles. The panel itself is periodic even when
the variables and bias are not. -/
structure FixedPanel (c : Hy Scene) : Prop where
  standard : Std YY c
  smooth : Ev (c.Smooth ⊤)
  timed : Ev (∃ pad > 0, c.Timed pad)
  periodic : Ev (∃ P, c.Periodic P)

/-- Region where a sensor may need its input field. -/
def receiver (s : Scene) : Set (V 4) :=
  s.setup.sensors ∪ footprint s.paint.recv

variable [Session] {p : Precision} {W U : Work} {t : Var ℝ} {s : Var Scene}

/-- Playable scene: fixed panel, with accessible allocator variables and bias. -/
structure ReadyBoard (p : Precision) (W : Work) (s : Var Scene) : Prop where
  fixed : ∃ c : Hy Scene, FixedPanel c ∧ Here W (panel s = c) ∧
    EvalSetup (plan p) W c.setup ∧ EvalPaint (plan p) W c.paint
  xi : ∀ ⦃U : Work⦄, U ⊒[model] W →
    ∀ n : Var ℤ, Comp (plan p) U (Int.cast (R := ℝ) n) → ∀ i : Hy ℕ, Comp (plan p) U (s.xi n i)
  bias : ∀ ⦃U : Work⦄, U ⊒[model] W →
    ∀ n : Var ℤ, Comp (plan p) U (Int.cast (R := ℝ) n) → Comp (plan p) U (s.paint.bias n)

lemma ReadyBoard.mono (h : ReadyBoard p W s) (e : U ⊒[model] W) : ReadyBoard p U s where
  fixed :=
    let ⟨c, hc, he, hs, hp⟩ := h.fixed
    ⟨c, hc, he.mono e, hs.mono e, hp.mono e⟩
  xi _ e' := h.xi (e'.trans e)
  bias _ e' := h.bias (e'.trans e)

local notation "G" => Ten ℝ

/-- Trial field available at the sensors near time `t`. Only values and
first derivatives need to be computable. -/
structure Feed (p : Precision) (W : Work) (t : Var ℝ) (s : Var Scene)
    (u : Var (Ground G)) : Prop where
  bound [Point] : Active W → ∀ x : Hy (V 4), Lim (x 0 - t) → Ev (x ∈ receiver s) →
    Ev (ContDiffAt ℝ 2 u.uncurry x) ∧ Lim ‖WJ.j2 u.uncurry x‖ ∧
      Warm Reduced.Good (u.uncurry x)
  eval : ∀ ⦃U : Work⦄, U ⊒[model] W → ∀ x : Var (V 4), Comp (plan p) U x →
    (∀ [Point], Active U → Lim (x 0 - t)) → Here U (x ∈ receiver s) →
      Comp (plan p) U (WJ.j1 u.uncurry x)

lemma Feed.mono {u : Var (Ground G)} (h : Feed p W t s u) (e : U ⊒[model] W) : Feed p U t s u where
  bound a := h.bound (a.up e)
  eval _ e' := h.eval (e'.trans e)

/-- Similarly for a direction field. Moderate, not necessarily limited. -/
structure DirFeed (p : Precision) (W : Work) (t : Var ℝ) (s : Var Scene)
    (u : Var (Ground G)) : Prop where
  bound [Point] : Active W → ∀ x : Hy (V 4), Lim (x 0 - t) → Ev (x ∈ receiver s) →
    Ev (ContDiffAt ℝ 2 u.uncurry x) ∧ ‖WJ.j2 u.uncurry x‖ ≲[(plan p).poly] 1
  eval : ∀ ⦃U : Work⦄, U ⊒[model] W → ∀ x : Var (V 4), Comp (plan p) U x →
    (∀ [Point], Active U → Lim (x 0 - t)) → Here U (x ∈ receiver s) →
      Comp (plan p) U (WJ.j1 u.uncurry x)

lemma DirFeed.mono {u : Var (Ground G)} (h : DirFeed p W t s u) (e : U ⊒[model] W) : DirFeed p U t s u where
  bound a := h.bound (a.up e)
  eval _ e' := h.eval (e'.trans e)

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
