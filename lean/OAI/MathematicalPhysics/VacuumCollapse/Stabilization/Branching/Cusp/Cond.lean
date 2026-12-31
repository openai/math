module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabCuspRoll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp

open scoped Names

open_stabilization_methods

/-!
# Domain conventions for the cusp engine

Regular inputs. Only local coefficients near a tip are needed for the
slots. Use the unactuated coefficients of the shrinking reduced equation.
See Hc4.

Use two-sided derivatives on closed slabs. Require a baseline regularity
`Class` of settings and wave field (separately from the slots). The value-range
conditions only concern the tip and ensure nonsingular sliced geometry there.
A support footprint, for playback, is measured in the aligned coordinates,
with a small enough cutoff that its Eulerian image satisfies a footprint bound.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Cusp

open _root_.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg SmoothBranching.Bichar Set SmoothBranching.WJ
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances

/-- Reserve for the jets read by the slot equations. -/
def buffer (θ : Turf) := 100 * N θ

structure Bright (θ : Turf) (r : Rates) : Prop where
  valid : r.Valid θ.a
  near : |r.s - θ.Splan| < 0.01

variable {θ : Turf}

namespace Input
open SmoothBranching.Cusp.Input

variable (i : Input θ)

def met : Met := fun z => Reduced.decode (i.u.uncurry z)

def bodyMet : Met := fun z => EAlg.mat (Reduced.body (i.u.uncurry z))

abbrev frame : ℝ → Slot θ.a := fun t => (i.q t).frame

def tip (t : ℝ) : V 4 := (i.frame t).pt t

/-- Spatial support including the collar. -/
def footprint (cut t : ℝ) : Set (V 3) :=
  (i.frame t).X '' Metric.closedBall 0 cut

def env (z : V 4) : Reduced.Param :=
  (j1 i.s.uncurry z, (Pi.single 0 (-2), 0), 0, 0)

def lc (z : V 4) : LC SymIx ℝ :=
  Reduced.form.lin (i.env z, j2 i.u.uncurry z)

def dlc (v : Input θ) (z : V 4) : LC SymIx ℝ :=
  fderiv ℝ Reduced.form.lin (i.env z, j2 i.u.uncurry z)
    ((j1 v.s.uncurry z, 0), j2 v.u.uncurry z)

def al {I K : Type*} [Ring K] [Algebra ℝ K] [DecidableEq I]
    (l : V 4 → LC I K) (z : V 4) : LC I K :=
  let x := chart i.frame z
  (l x).push (j2 (unchart i.frame) x)

def alc : V 4 → LC SymIx ℝ := i.al i.lc

def dalc (v : Input θ) (z : V 4) : LC SymIx ℝ :=
  deriv (fun h : ℝ => (i + h • v).alc z) 0

def dmet (v : Input θ) : Met :=
  fun z => fderiv ℝ Reduced.decode (i.u.uncurry z) (v.u.uncurry z)

def constraint (z : V 4) : V 4 :=
  Reduced.C (i.env z, j1 i.u.uncurry z)

/-- No regularity of slots included. -/
structure Class (k : ℕ) (T : Set ℝ) : Prop where
  s : i.s.Class k T
  u : i.u.Class k T

def QClass (k : ℕ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, ContDiffAt ℝ k i.q t

structure Fine (T : Set ℝ) : Prop where
  bright : Bright θ i.r
  ok : ∀ t ∈ T, (i.frame t).OK
  good : ∀ t ∈ T, Reduced.Good (i.u.uncurry (i.tip t))

structure Well (cut : ℝ) (T : Set ℝ) : Prop extends Fine i T where
  pos : 0 < cut
  small : ∀ t ∈ T, i.footprint cut t ⊆ Metric.ball 0 0.12

structure Reg (cut : ℝ) (T : Set ℝ) : Prop extends Well i cut T where
  base : i.Class (buffer θ) T

structure Periodic (P : ℝ) : Prop where
  s : Function.Periodic i.s P
  u : Function.Periodic i.u P
  q : Function.Periodic i.q P

/-- Dampability along the tip at a period. -/
def Damped (P : ℝ) : Prop :=
  ∃ e : V 4 → Mat 4 4 × Mat 4 4, Function.Periodic e (tx P 0) ∧
    ∀ t, let z := i.tip t
         ContDiffAt ℝ 1 e z ∧ Reduced.Damped (i.s.uncurry z)
           (Reduced.body (i.u.uncurry z)) (i.constraint z) (j1 e z)

variable {i} {v : Input θ} {k k' : ℕ} {T T' : Set ℝ} {cut : ℝ}

lemma Class.of_le (h : i.Class k T) (hle : k' ≤ k) : i.Class k' T :=
  ⟨h.s.of_le hle, h.u.of_le hle⟩

lemma Class.mono (h : i.Class k T) (hs : T' ⊆ T) : i.Class k T' :=
  ⟨h.s.mono hs, h.u.mono hs⟩

lemma Class.zero : Class (θ := θ) 0 k T := ⟨.zero, .zero⟩

lemma Class.add (hi : i.Class k T) (hv : v.Class k T) : (i + v).Class k T :=
  ⟨hi.s.add hv.s, hi.u.add hv.u⟩

lemma Class.smul (hi : i.Class k T) (a : ℝ) : (a • i).Class k T :=
  ⟨hi.s.smul a, hi.u.smul a⟩

lemma QClass.of_le (h : i.QClass k T) (hle : k' ≤ k) : i.QClass k' T :=
  fun t ht => (h t ht).of_le (by exact_mod_cast hle)

lemma QClass.mono (h : i.QClass k T) (hs : T' ⊆ T) : i.QClass k T' :=
  fun t ht => h t (hs ht)

lemma Fine.mono (h : i.Fine T) (hs : T' ⊆ T) : i.Fine T' :=
  ⟨h.bright, fun t ht => h.ok t (hs ht), fun t ht => h.good t (hs ht)⟩

lemma Well.mono (h : i.Well cut T) (hs : T' ⊆ T) : i.Well cut T' :=
  ⟨h.toFine.mono hs, h.pos, fun t ht => h.small t (hs ht)⟩

lemma Reg.mono (h : i.Reg cut T) (hs : T' ⊆ T) : i.Reg cut T' :=
  ⟨h.toWell.mono hs, h.base.mono hs⟩

variable [Engine]

lemma Law.mono (h : i.Law T) (hs : T' ⊆ T) : i.Law T' :=
  fun t ht => h t (hs ht)

lemma DLaw.mono (h : i.DLaw v T) (hs : T' ⊆ T) : i.DLaw v T' :=
  fun t ht => h t (hs ht)

lemma DLaw.zero : i.DLaw 0 T := by
  intro t _
  rw [LinearMap.map_zero]
  exact hasDerivAt_const t _

lemma DLaw.add {w : Input θ} (hv : i.DLaw v T) (hw : i.DLaw w T) :
    i.DLaw (v + w) T := by
  intro t ht
  rw [map_add]
  exact (hv t ht).add (hw t ht)

lemma DLaw.smul (hv : i.DLaw v T) (a : ℝ) : i.DLaw (a • v) T := by
  intro t ht
  rw [map_smul]
  exact (hv t ht).const_smul a

end Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp
