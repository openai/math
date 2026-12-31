module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.StabLaserRayDeployment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Across
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox

/-!
# Probe extension estimate

See Xp2 and Ah5. At a rendered station and for a pair of separated
probes, continue their single-phase expansions from a collar to the
second chamber to cover the observations there. This only requires
**finite** accuracies there. We deduce smallness of the single
and mixed changes both of allocator readings and of fields on a pin locus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Ultra EAlg Cal Stab Stab.Laser Stab.Laser.Ray Wedge Deployment
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

abbrev State := Ground (Ten ℝ)
abbrev Amp := V 4 → Ten ℂ

variable {θ : Turf}

def axes : Finset ℕ := {0, 1}
def stripe (M : Mold) : Set (V 4) := M.f ⁻¹' Ioo (-1) 0

/-- The thin rays stay separated in the outer zone. -/
structure Separate (M : Mold) (d d' : Deployment) (a : ℝ) : Prop where
  pos : 0 < a
  small : a < 1
  west (x : V 4) (h : rad (sp x) ≤ 0.133) (hm : -1 ≤ M.f x) :
    d.j.ρ x ≤ a → a < d'.j.ρ x
  east (x : V 4) (h : rad (sp x) ∈ Icc 0.114 0.195) :
    (swap d.j).ρ x ≤ a → a < (swap d'.j).ρ x

/-- Solutions with same setup and allocator input. -/
structure Same (s : Show θ) (u v : State) : Prop where
  u_per : Function.Periodic u s.P
  v_per : Function.Periodic v s.P
  west (t : ℝ) : EqOn (s.scene.F u t) 0 Ha.ki
  east : Ha.Pairing s.east s.xi s.cap u v

/-- Square of solutions, with polynomial bounds. -/
structure Actual (s : Show θ) (u v : HC State) : Prop where
  left : Ev (vertex ∅ u = s.u)
  right : Ev (vertex ∅ v = s.v)
  exact : Ev (OnCube axes (Same s u v))
  u_iso : u ≲g[poly, (Ground.Iso (θ.S - 100) univ).box (box axes)] 1
  v_iso : v ≲g[poly, (Ground.Iso θ.pitch univ).box (box axes)] 1

def signal [UIdx] (l : Pose) (d : Deployment) (A : Amp) (x : V 4) : Ten ℝ :=
  fun j => (Complex.exp (Complex.I * K * (l.f (d.j.φ x))) * A x j).re

def error (M : Mold) (f : Hy (V 4 → Ten ℝ)) : Prop :=
  ∀ x : Hy (V 4), Ev (x ∈ stripe M) → jnorm 1000000000 f x ≺[poly] 1

/-- Single coefficient on the collar. -/
def Seed (P : ℝ) (M : Mold) (l : Pose) (d : Deployment) (a : ℝ)
    (w : Hy State) : Prop :=
  ∃ A : Hy Amp, Ev (Function.Periodic A (tx P 0)) ∧
    (∀ x : Hy (V 4), Ev (x ∈ stripe M) → AllJetAt .base 1 A x) ∧
    Ev (∀ x ∈ stripe M, a < d.j.ρ x → A x = 0) ∧
    error M (w.uncurry - signal l d A)

def Narrow (M : Mold) : Prop :=
  M.cap 2 ⊆ {x | rad (sp x) < 0.112}

/-- Output accuracy on the square. -/
structure Small (env : Cal.Env) (s : Show env.θ) (v : HC State) : Prop where
  reader (t : Finset ℕ) (ht : t ⊆ axes) (nt : t.Nonempty) (x : Hy (V 4)) :
    ‖x‖ ≲ 1 →
    Ev (rad (sp x) ∈ Ioo 0.123 0.194) → Ev (sp x ∈ env.farm.locus) →
    jnorm 100 (coef t v).uncurry x ≲ (K ^ 2)⁻¹
  output (t : Finset ℕ) (ht : t ⊆ axes) (nt : t.Nonempty)
      (n : ℤ) (i : ℕ) :
    coef t (s.expansion.output v n i) ≲ (K ^ 2)⁻¹

class API [Stage] : Prop where
  separate {env s M l l' d d'} :
    Rendered env true s → Mold.Built M s.ref →
    Deployment.Valid env true s l d → Deployment.Valid env true s l' d' →
    l.Pair s.site.shell l' → l.SingleHit (cap true) s.site.shell l' →
    ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0), Separate M d d' a

  small {env s M l l' d d' a} {u v : HC State} :
    Rendered env true s → Mold.Built M s.ref → Narrow M →
    Deployment.Valid env true s l d → Deployment.Valid env true s l' d' →
    Separate M d d' a → Actual s u v →
    Seed s.P M l d a (coef {0} u) → Seed s.P M l' d' a (coef {1} u) →
    error M (coef axes u).uncurry →
    Small env s v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Extension
