module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sky

/-!
# Privacy data for a kick

Cd2, Cf. Specify a course for a probe kick along an oriented slab. To leave
certain observations unaffected, list trajectory pieces ("fibers") to
avoid, in addition to all bridges. On the course we ask for distinctness
from these trajectories at the level of **directions**, comparing at
all echoes of the observation window. Thus it's unnecessary to rule out
self intersections or same-position encounters with other observations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick

set_option autoImplicit false
@[expose] public section
noncomputable section

open Bichar Cal Set

/-- Observe a trajectory or part thereof. -/
structure Fiber where
  t : ℝ
  z : Phase
  times : Set ℝ

namespace Fiber

variable (f : Fiber)

def path (g : Met) (t : ℝ) := pRay g f.t f.z t
def point (g : Met) (t : ℝ) := tx t (f.path g t).1
def image (g : Met) := f.point g '' f.times

structure Good (e : Env) (s : Site) (f : Fiber) : Prop where
  closed : IsClosed f.times
  lives : ∀ t ∈ f.times, Lives s.i f.t f.z t
  gap : ∀ t ∈ f.times, s.shell.sheet.gap (f.point s.i t) ≤ 0
  past : BddBelow f.times ∨
    (∃ n ∈ e.circuit.nodes, Hb.EndsAt s.i .unstable (s.program.bridge n) f.t f.z) ∨
    (∃ v p, Beam e.farm s.shell v p ∧
      ∀ t ∈ f.times, ReachI s.shell v p (f.point s.i t))
  future : BddAbove f.times ∨
    (∃ n ∈ e.circuit.nodes, Hb.EndsAt s.i .stable (s.program.bridge n) f.t f.z) ∨
    (∃ x, f.z = s.shell.sheet.phase f.t x ∧ rad x = 1)

end Fiber

structure Course where
  A : ℝ
  B : ℝ
  z : Phase
  J : Set ℝ
  fibers : Finset Fiber

namespace Course

variable (c : Course)

def path (g : Met) (t : ℝ) := pRay g c.A c.z t
def point (g : Met) (t : ℝ) := tx t (c.path g t).1

/-- Specify a target arc and a window on it where we may fire. -/
structure Good (e : Env) (s : Site) (G : Gallery) (c : Course) : Prop where
  lives : Lives s.i c.A c.z c.B
  gap : ∀ t ∈ uIcc c.A c.B, s.shell.sheet.gap (c.point s.i t) < 0
  op : IsOpen c.J
  ne : c.J.Nonempty
  sub : c.J ⊆ uIoo c.A c.B
  port : ∀ t ∈ c.J, ∃ q, (c.point s.i t, q) ∈ G
  fibers : ∀ f ∈ c.fibers, f.Good e s
  bridge : ∀ t ∈ c.J, ∀ n ∈ e.circuit.nodes,
    c.path s.i t ≠ pRay s.i 0 (s.program.bridge n) t
  different : ∀ t ∈ c.J, ∀ f ∈ c.fibers, ∀ k : ℤ, t + k * s.P ∈ f.times →
    c.path s.i t ≠ f.path s.i (t + k * s.P)
  self : ∀ t ∈ c.J, ∀ k : ℤ, k ≠ 0 → t + k * s.P ∈ uIcc c.A c.B →
    c.path s.i t ≠ c.path s.i (t + k * s.P)

def rate (g : Met) (t : ℝ) : V 3 → ℝ :=
  skyRate (g (c.point g t)) (c.path g t).2

def normalize (g : Met) (t : ℝ) : V 3 → V 3 :=
  sky (g (c.point g t)) (c.path g t).2

/-- Firing cap at time t. -/
structure Cap (s : Site) (G : Gallery) (c : Course) (t : ℝ) (U : Set (V 3)) : Prop where
  mem : t ∈ c.J
  op : IsOpen U
  ne : U.Nonempty
  gallery : ∀ q ∈ U, (c.point s.i t, q) ∈ G
  rate : ∀ q ∈ U, 0 < c.rate s.i t q
  hits {q q' : V 3} {k : ℤ} {x : V 4} :
    q ∈ U → q' ∈ U → dir q ≠ dir q' →
    ReachI s.shell (c.point s.i t) q x →
    ReachI s.shell (c.point s.i t) q' (x + tx (k * s.P) 0) →
    k = 0 ∧ x = c.point s.i t

/-- Test-set of quiet; require ordinary interior at bridges,
so germs can be propagated from arbitrarily deep.
-/
structure Rest (e : Env) (s : Site) (c : Course) (S : Set (V 4)) : Prop where
  fibers : ∀ f ∈ c.fibers, f.image s.i ⊆ S
  red : ∀ t, s.shell.redPoint t ∈ S
  bridge : ∀ n ∈ e.circuit.nodes, ∀ t, s.program.bridgePoint s.i n t ∈ interior S

lemma Rest.inter {e : Env} {s : Site} {c : Course} {S T : Set (V 4)}
    (h : c.Rest e s S) (k : c.Rest e s T) : c.Rest e s (S ∩ T) where
  fibers f hf _ hx := ⟨h.fibers f hf hx, k.fibers f hf hx⟩
  red t := ⟨h.red t, k.red t⟩
  bridge n hn t := by rw [interior_inter]; exact ⟨h.bridge n hn t, k.bridge n hn t⟩

end Course

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick
