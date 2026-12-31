module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Requested
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Path
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothBranchingCx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Pot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Persistent laser arcs

Each stage carries a nominal path, its first derivative and a finite bank
of nilpotent (linearized) responses at unit twists (cf. Hl2.4). The nominal
path is internal; no continuity in twist is needed, and we let responses
depend externally on twist. A real probe is either a genuine derivative or
a real component in a nilpotent response.

We use a single path parameter space throughout. When parameters are locked
we retract rather than changing this space.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
open SmoothBranching.Ultra

/-- Numbers of detuning, allocator, and remaining outputs. -/
class Keys where
  d : Cal.Env → ℕ
  o : Cal.Env → ℕ
  b : Cal.Env → ℕ

variable [Keys]

abbrev Cue (e : Cal.Env) := Pole.Pot e.n × V (Keys.d e) × V (Keys.o e) × V (Keys.b e)
abbrev OKey (e : Cal.Env) := Fin (Keys.o e)

/-- Arc in a real vector space. -/
structure Arc (e : Cal.Env) (E : Type*) [AddCommGroup E] [Module ℝ E] where
  fn : Hy (Cue e → E)
  vel : Hy (Cue e → Cue e → E)
  nil (p : Hy (Cue e)) (z : Hy ℂ) (i : OKey e) : Hy (Cx E)

/-- A real probe. -/
inductive Sting (e : Cal.Env)
  | tangent (v : Hy (Cue e))
  | nil (z : Hy ℂ) (i : OKey e) (part : Bool)

def pulse : Scale where
  K := ↑(fresh 0)
  huge := huge_fresh

variable {e : Cal.Env} {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Only bounded probes on the unit circle are used. -/
def Sting.Good : Sting e → Prop
  | .tangent v => ‖v‖ ≲ 1
  | .nil z _ _ => Ev (‖z‖ = 1)

def Arc.grad (a : Arc e E) (p : Hy (Cue e)) : Sting e → Hy E
  | .tangent v => a.vel p v
  | .nil z i false => (a.nil p z i).re
  | .nil z i true => (a.nil p z i).im

/-- Reparametrization jet. -/
structure Tilt (e : Cal.Env) where
  fn : Hy (Cue e → Cue e)
  vel : Hy (Cue e → Cue e → Cue e)

/-- Reparametrization. -/
def Arc.pre (a : Arc e E) (t : Tilt e) : Arc e E where
  fn p := a.fn (t.fn p)
  vel p v := a.vel (t.fn p) (t.vel p v)
  nil p z i := a.nil (t.fn p) z i

/-- Linear map on arcs. -/
def Arc.map (L : Hy (E →ₗ[ℝ] F)) (a : Arc e E) : Arc e F where
  fn p := L (a.fn p)
  vel p v := L (a.vel p v)
  nil p z i := Cx.map L (a.nil p z i)

/-- Transform a probe by reparametrization. -/
def Tilt.change (t : Tilt e) (p : Hy (Cue e)) : Sting e → Sting e
  | .tangent v => .tangent (t.vel p v)
  | .nil z i w => .nil z i w

theorem Arc.grad_pre (a : Arc e E) (t : Tilt e) (p : Hy (Cue e)) (s : Sting e) [UIdx] :
    (a.pre t).grad p s = a.grad (t.fn p) (t.change p s) := by
  cases s with
  | tangent => rfl
  | nil _ _ b => cases b <;> rfl

theorem Arc.grad_map (a : Arc e E) (L : Hy (E →ₗ[ℝ] F)) (p : Hy (Cue e)) (s : Sting e) [UIdx] :
    (a.map L).grad p s = L (a.grad p s) := by
  cases s with
  | tangent => rfl
  | nil _ _ b => cases b <;> rfl

/-- Reparametrization from the `r` to the `r'` box. -/
structure Tilt.Good (t : Tilt e) (r r' : ℝ) : Prop where
  jets : Ev (Jets .ofNorm (Metric.ball 0 r) t.fn t.vel)
  maps : Ev (Set.MapsTo t.fn (Metric.ball 0 r) (Metric.ball 0 r'))
  origin : Ev (t.fn 0 = 0)
  power : Ev (∀ p ∈ Metric.ball 0 r, (t.fn p).1 = p.1)
  safe (p v : Hy (Cue e)) : Ev (‖p‖ < r) → ‖v‖ ≲ 1 → ‖t.vel p v‖ ≲ 1

namespace Tilt

def id : Tilt e where
  fn p := p
  vel _ v := v

def comp (u t : Tilt e) : Tilt e where
  fn p := u.fn (t.fn p)
  vel p v := u.vel (t.fn p) (t.vel p v)

variable {t u : Tilt e} {r r' r'' : ℝ}

namespace Good

theorem lt (h : t.Good r r') (p : Hy (Cue e)) (hp : Ev (‖p‖ < r)) :
    Ev (‖t.fn p‖ < r') := (h.maps.and hp).mono fun ⟨hm, hp⟩ =>
  mem_ball_zero_iff.mp (hm (mem_ball_zero_iff.mpr hp))

theorem change (h : t.Good r r') (p : Hy (Cue e)) (hp : Ev (‖p‖ < r))
    (s : Sting e) (hs : s.Good) : (t.change p s).Good := by
  cases s with
  | tangent v => exact h.safe _ _ hp hs
  | nil => exact hs

theorem comp (g : u.Good r' r'') (h : t.Good r r') : (u.comp t).Good r r'' := by
  refine ⟨?_, ?_, ?_, ?_, fun p v hp hv => g.safe _ _ (h.lt _ hp) (h.safe _ _ hp hv)⟩
  · filter_upwards [g.jets, h.jets, h.maps] with _ h₁ h₂ hm using h₁.comp h₂ hm
  · filter_upwards [g.maps, h.maps] with _ h₁ h₂ using h₁.comp h₂
  · filter_upwards [g.origin, h.origin] with _ h₁ h₂ using show u.fn (t.fn 0) = 0 by rwa [h₂]
  · filter_upwards [g.power, h.power, h.maps] with _ h₁ h₂ hm p hp using
      (h₁ _ (hm hp)).trans (h₂ p hp)

theorem id (h : r ≤ r') : (Tilt.id (e := e)).Good r r' := by
  refine ⟨.of_forall ?_, .of_forall (fun hp => Metric.ball_subset_ball h hp),
    .of_forall rfl, .of_forall (fun _ _ => rfl), fun _ _ _ h => h⟩
  exact Jets.of_contDiffOn Metric.isOpen_ball contDiffOn_id (fun p _ => by
    change ⇑(fderiv ℝ _root_.id p) = _
    rw [fderiv_id]; rfl)

end Good
end Tilt

theorem Arc.pre_id (a : Arc e E) : a.pre Tilt.id = a := rfl

theorem Arc.pre_pre (a : Arc e E) (u t : Tilt e) :
    (a.pre u).pre t = a.pre (u.comp t) := rfl

instance : Inhabited (Arc e E) := ⟨⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
