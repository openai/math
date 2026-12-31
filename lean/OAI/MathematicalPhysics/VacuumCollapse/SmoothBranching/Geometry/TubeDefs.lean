module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Sliced cylinders with spacelike lateral faces

Reusable for reachability, persistence, and the signal tests upstream
(e.g., Xa1.3). Here we only have chamber geometry, not placement.

Time set `I` in applications is an interval; `rad` is Euclidean radius.
All lateral faces are oriented for increasing radius, i.e., inflow at
the inner face and outflow at the outer face. There need not be an inner
face: for the disk use inner radius zero.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

open Set

def shell (a b : ℝ) := {x : V 4 | rad (sp x) ∈ Icc a b}

def tube (a b : ℝ) (I : Set ℝ) :=
  {x : V 4 | x 0 ∈ I ∧ rad (sp x) ∈ Icc a b}

def RadialAt (g : V 4 → Mat 4 4) (x : V 4) : Prop :=
  (Cone.ofSlice (g x)).temporal (grad (fun y => rad (sp y)) x)

def Radial (g : V 4 → Mat 4 4) (r : ℝ) : Prop :=
  ∀ x : V 4, rad (sp x) = r → RadialAt g x

structure Tube (g : V 4 → Mat 4 4) (a b : ℝ) (I : Set ℝ) : Prop where
  inner_nonneg : 0 ≤ a
  lt : a < b
  reg : ∀ x ∈ tube a b I, Bichar.Regular g x
  inflow : a ≠ 0 → ∀ x ∈ tube a b I, rad (sp x) = a → RadialAt g x
  outflow : ∀ x ∈ tube a b I, rad (sp x) = b → RadialAt g x

abbrev Setup (g : V 4 → Mat 4 4) (a b : ℝ) :=
  Tube g a b univ

variable {g : V 4 → Mat 4 4} {a b : ℝ} {I J : Set ℝ}

lemma tube_univ : tube a b univ = shell a b := by
  simp [tube, shell]

lemma tube_mono (h : I ⊆ J) : tube a b I ⊆ tube a b J :=
  fun _ hx => ⟨h hx.1, hx.2⟩

lemma Tube.mono (t : Tube g a b I) (h : J ⊆ I) : Tube g a b J :=
  ⟨t.inner_nonneg, t.lt, fun x hx => t.reg x (tube_mono h hx),
    fun ha x hx => t.inflow ha x (tube_mono h hx),
    fun x hx => t.outflow x (tube_mono h hx)⟩

lemma Tube.regular (t : Tube g a b univ) (x) (hx : x ∈ shell a b) : Bichar.Regular g x :=
  t.reg x ⟨trivial, hx⟩

lemma Tube.inner (t : Tube g a b univ) (ha : a ≠ 0) : Radial g a :=
  fun x hx => t.inflow ha x ⟨trivial, hx.ge, hx.le.trans t.lt.le⟩ hx

lemma Tube.outer (t : Tube g a b univ) : Radial g b :=
  fun x hx => t.outflow x ⟨trivial, t.lt.le.trans hx.ge, hx.le⟩ hx

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
