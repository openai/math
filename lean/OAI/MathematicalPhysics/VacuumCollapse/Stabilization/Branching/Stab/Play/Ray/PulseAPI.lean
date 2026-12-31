module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Cond
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.TwistAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray

open scoped Names

open_stabilization_methods

/-!
# Ray-jet pulses

Contract for the ordinary Taylor correction on the ray, V.H4, Hh3.1.
Use smooth representatives and their actual spacetime jets; ordinary
Eulerian fields, no wedge regularity required here.

We need: solution with arbitrary reduced wave residual jets; repair
of both wave and constraint modulo flat, preserving a given defect
under one period; and a homogeneous pulse exciting any given nonneutral
frame obstruction. Frames here are those of the base. The frame ODE
(and remaining-slot ODEs) will be solved after the correction.

No estimates or parameter-uniformity are needed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching

open Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg SmoothBranching.WJ
open scoped ContDiff Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances

variable {θ : Turf}

local notation "G" => Ten ℝ
local notation "H" => V 4 → G

/-- Local model with aligned frame. Use globally smooth extensions,
though the metric only needs to be good near the ray. -/
structure Model (i : Input θ) (P : ℝ) : Prop where
  fine : i.Fine Set.univ
  per : i.Periodic P
  s : ContDiff ℝ ∞ i.s.uncurry
  u : ContDiff ℝ ∞ i.u.uncurry
  q : ContDiff ℝ ∞ i.q
  aligned : Frame.Aligned P i.met i.r i.frame

/-- Enough of the equations on one side to obtain Bianchi identities
in jets. -/
def Rich (i : Input θ) : Prop :=
  ∀ t, i.tip t ∈ closure (interior {x |
    Reduced.form.resid (i.env x, j2 i.u.uncurry x) = 0 ∧ i.constraint x = 0})

def op (i : Input θ) (h : H) : H :=
  fun x => (i.lc x).resid (j2 h x)

def cons (i : Input θ) (h : H) (x : V 4) : V 4 :=
  fderiv ℝ Reduced.C (i.env x, j1 i.u.uncurry x) (0, j1 h x)

def metric (i : Input θ) (h : H) : Bichar.Met :=
  fun x => fderiv ℝ Reduced.decode (i.u.uncurry x) (h x)

def Flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Input θ) (f : V 4 → E) : Prop :=
  ∀ t n, iteratedFDeriv ℝ n f (i.tip t) = 0

def Both (i : Input θ) (h : H) : Prop :=
  Flat i (op i h) ∧ Flat i (cons i h)

def defect {α E : Type*} [Add α] [AddCommGroup E] [Module ℝ E]
    (p : α) (z : ℂ) (h : Cx (α → E)) (w : ℂ) : α → E :=
  fun x => h w (x + p) - h (w * z) x

class PulseAPI : Prop where
  wave {θ : Turf} {i : Input θ} {P : ℝ} (hi : Model i P)
      {z : ℂ} (hz : z ≠ 0)
      {f : Cx H} (hf : ∀ w, ContDiff ℝ ∞ (f w)) (ht : f.Twist (tx P 0) z) :
      ∃ h : Cx H, (∀ w, ContDiff ℝ ∞ (h w)) ∧ h.Twist (tx P 0) z ∧
        ∀ w, Flat i (op i (h w) - f w)
  repair {θ : Turf} {i : Input θ} {P : ℝ} (hi : Model i P) (hr : Rich i)
      {z : ℂ} (hz : z ≠ 0)
      {h : Cx H} (hh : ∀ w, ContDiff ℝ ∞ (h w))
      (he : ∀ w, Both i (defect (tx P 0) z h w)) :
      ∃ v : Cx H, (∀ w, ContDiff ℝ ∞ (v w)) ∧ v.Twist (tx P 0) z ∧
        ∀ w, Both i (h w + v w)
  pulse {θ : Turf} {i : Input θ} {P : ℝ} (hi : Model i P)
      {j : Frame.Mode θ.a} (hj : ¬ j.neutral) :
      ∃ h : H, ContDiff ℝ ∞ h ∧
        (∀ x, h (x + tx P 0) = j.mult i.r P • h x) ∧
        Flat i (op i h) ∧ (Rich i → Flat i (cons i h)) ∧
        Frame.Control P i.met i.r i.frame j (metric i h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray
