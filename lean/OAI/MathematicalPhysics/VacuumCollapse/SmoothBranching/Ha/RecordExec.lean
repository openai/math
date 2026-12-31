module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Record
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch

/-!
# Computational interface for settings in the dictionary
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false
public section

open Feas Ultra

structure EvalSetup (P : Plan) (W : Work) (s : Hy Setup) : Prop where
  span : Comp P W s.span
  localS : ∀ ⦃U⦄, U ⊒[P] W →
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (s.localS t x)
  recvX : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Hy ℕ,
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (s.recvX i t x)
  sendX : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Hy ℕ,
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (s.sendX i t x)
  recvC : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Hy ℕ,
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (s.recvC i t x)
  sendC : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Hy ℕ,
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (s.sendC i t x)
  recvA : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Hy ℕ,
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (s.recvA i t x)
  sendA : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Hy ℕ,
    ∀ t : Var ℝ, Comp P U t → ∀ x : Var (V 3), Comp P U x → Comp P U (s.sendA i t x)

theorem EvalSetup.mono {P : Plan} {W U : Work} {s : Hy Setup}
    (h : EvalSetup P W s) (e : U ⊒[P] W) : EvalSetup P U s where
  span := h.span.mono e
  localS _ h' := h.localS (h'.trans e)
  recvX _ h' := h.recvX (h'.trans e)
  sendX _ h' := h.sendX (h'.trans e)
  recvC _ h' := h.recvC (h'.trans e)
  sendC _ h' := h.sendC (h'.trans e)
  recvA _ h' := h.recvA (h'.trans e)
  sendA _ h' := h.sendA (h'.trans e)

class RecordPlay [Recorder] : Prop where
  record {P : Plan} {W : Work} (per : Hy ℝ) (s : Hy Setup) (hf : Ev (Recordable per s))
    (hstd : Std P.stage s) (hp : Std P.stage per) (hcomp : Comp P W per) :
    EvalSetup P W s

class SwitchPlay : Prop where
  eval {P : Plan} {W : Work} {z : Var (V 4)} : Comp P W z →
    Here W (0.05 ≤ rad (sp z) ∧ rad (sp z) ≤ 1) →
    Comp P W (WJ.j2 World.switch z)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
