module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.Key
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamDefs

/-!
# Requests to laser expansions

There is both a family of nonlinear solutions and a range of
linearized solutions at each member of this family, all approximate
to high order. This file specifies the requests made of them. Compare
Hl2–3.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

namespace Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra EAlg Port.Control
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

set_option genInjectivity false
set_option genSizeOf false

variable [Keys] {e : Cal.Env}

/-- Request to the laser expansion.

* Nonlinear: build a member of a family.
* Nil: a nilpotent solution (homogeneous at a unit twist, for
  a chosen direction).
* Control: solution with targets, using controls (at a unit twist).
* Pin: solution with targets and no controls, over specific sets of
  gains and twists.

In each case we specify a point in the parameter box. `force` asks
for a particular RHS and `act` for perturbation of the wired
parameters. Both are scaled by the reciprocal frequency in the equation.
-/
structure Request (e : Cal.Env) where
  kind : Kind
  point : Hy (Cue e)
  twist : Hy ℂ
  force : Hy (Cx (Ground (Ten ℝ)))
  act : Hy (Cx (Ground Reduced.Param))
  spur : Option (OKey e)

namespace Request

def gain (r : Request e) : Hy ℝ := r.point.1

def nl (p : Hy (Cue e)) : Request e :=
  ⟨.nonlinear, p, 1, 0, 0, none⟩

def nil (p : Hy (Cue e)) (z : Hy ℂ) (i : OKey e) : Request e :=
  ⟨.nil, p, z, 0, 0, some i⟩

def target (k : Kind) (p : Hy (Cue e)) (z : Hy ℂ) (q : Hy (Cx (Ground (Ten ℝ))))
    (m : Hy (Cx (Ground Reduced.Param))) : Request e :=
  ⟨k, p, z, q, m, none⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Twisted smooth field of subpower size. -/
structure Spun (P : ℝ) (z : Hy ℂ) (q : Hy (Cx (Ground E))) : Prop where
  twist : Ev (Cx.Twist P z q)
  profile : Ev (∀ w, Ha.Profile ⊤ (q w))
  jet (w : Hy ℂ) (x : Hy (V 4)) : ‖w‖ ≲ 1 → ‖x‖ ≲ 1 →
    AllJetAt pulse.sub 1 (q w).uncurry x

omit [Keys] in
lemma Spun.zero {P : ℝ} {z : Hy ℂ} : Spun (E := E) P z 0 where
  twist := .of_forall (fun _ _ => rfl)
  profile := .of_forall (fun _ => ⟨contDiff_const, fun _ _ _ => rfl⟩)
  jet _ _ _ _ := .zero

end

variable {θ : Turf}

/-- Target hypotheses. No restrictions away from the red ray
for the force (even over nodes). The actuator target is supported at the
sensors/senders only. -/
structure TargetOK (s : Show θ) (z : Hy ℂ) (q : Hy (Cx (Ground (Ten ℝ))))
    (m : Hy (Cx (Ground Reduced.Param))) : Prop where
  force : Spun s.P z q
  act : Spun s.P z m
  away : ∃ δ : ℝ, 0 < δ ∧ Ev (∀ w y, ‖sp y - (s.site.shell.red (y 0)).1‖ < δ →
    (q w).uncurry y = 0)
  locus : Ev (∀ w, Ha.footprint (m w) ⊆ s.setup.locus)

omit [Keys] in
lemma TargetOK.zero {s : Show θ} {z : Hy ℂ} : TargetOK s z 0 0 where
  force := .zero
  act := .zero
  away := ⟨1,one_pos,.of_forall (fun _ _ _ => rfl)⟩
  locus := .of_forall (fun _ y hy => by
    have h : y ∈ tsupport (0 : V 4 → Reduced.Param) := hy.1
    rw [tsupport_zero] at h
    exact h.elim)

/-- Weather contour for the pinned spectral test. -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.Pinning (τ : Take θ) (R h : ℝ) (z : ℂ) : Prop :=
  h ∈ Set.Icc (0 : ℝ) 1 ∧ ‖z‖ ∈ Set.Icc (Real.exp (-2*τ.γ*τ.P)) R ∧
    (h = 1 ∨ ‖z‖ = R)

variable [Base]

/-- Admissible laser request. `R` is the outer pinning radius. -/
structure Good (r : Request e) (R : ℝ) : Prop where
  limited : ‖r.point‖ ≲ 1
  unit : r.kind ≠ .pin → Ev (‖r.twist‖ = 1)
  pin : r.kind = .pin → Ev ((Base.show0 e).Pinning R r.gain r.twist)
  ok : TargetOK (Base.show0 e) r.twist r.force r.act
  nonlinear : r.kind = .nonlinear → r = nl r.point
  nil : r.kind = .nil → ∃ i, r = Request.nil r.point r.twist i
  spur : r.kind ≠ .nil → r.spur = none

namespace Good

variable {p : Hy (Cue e)} {z : Hy ℂ} {R : ℝ}

lemma of_nl (hp : ‖p‖ ≲ 1) : (nl p).Good R where
  limited := hp
  unit _ := .of_forall (norm_one (α := ℂ))
  pin := by intro h; cases h
  ok := .zero
  nonlinear _ := rfl
  nil := by intro h; cases h
  spur _ := rfl

lemma of_nil (hp : ‖p‖ ≲ 1) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    (Request.nil p z i).Good R where
  limited := hp
  unit _ := hz
  pin := by intro h; cases h
  ok := .zero
  nonlinear := by intro h; cases h
  nil _ := ⟨i,rfl⟩
  spur h := (h rfl).elim

variable {q : Hy (Cx (Ground (Ten ℝ)))} {m : Hy (Cx (Ground Reduced.Param))}

lemma control (hp : ‖p‖ ≲ 1) (hz : Ev (‖z‖ = 1))
    (ok : TargetOK (Base.show0 e) z q m) :
    (target .control p z q m).Good R where
  limited := hp
  unit _ := hz
  pin := by intro h; cases h
  ok := ok
  nonlinear := by intro h; cases h
  nil := by intro h; cases h
  spur _ := rfl

lemma of_pin (hp : ‖p‖ ≲ 1) (hz : Ev ((Base.show0 e).Pinning R p.1 z))
    (ok : TargetOK (Base.show0 e) z q m) :
    (target .pin p z q m).Good R where
  limited := hp
  unit h := (h rfl).elim
  pin _ := hz
  ok := ok
  nonlinear := by intro h; cases h
  nil := by intro h; cases h
  spur _ := rfl

end Good

end Request

end

end Laser.GlobalK

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
