module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.Thread
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Tube.Defs

/-!
# Continuation contract for the conformal Cartan evolution

We work with germs through compact slabs bounded by strict outflow
walls. Prescribe the entire scale tractor `I`, and a compatible
feedback gauge for the threading component of the Cartan connection.
The feedback can use the history only with a strictly positive delay.

Input:

* Pregerm: a solution through the base.
* A priori bounds for any solution germ through any truncated slab.

Output: one germ on all such slabs, hence through their union.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix

open SmoothBranching

open SmoothBranching.CEFE

/-- Truncations with fixed inner end `a` and outer-wall range bounded by `r`. -/
structure Fits (a r : ℝ) (u : Tube) (T : ℝ) : Prop where
  good : u.Good T
  inner : u.a = a
  outer : u.b T ≤ r

/-- A functional prescribing the gauge component. -/
abbrev Drive := (V 4 → Raw) → V 4 → TAlg

/-- Smooth through a neighborhood. -/
def Smooth (K : Set (V 4)) (f : V 4 → Raw) : Prop :=
  ∀ᶠ z in 𝓝ˢ K, ContDiffAt ℝ ∞ f z

def vel (z : V 4) := sp (Thread.X z)

/-- Delayed smooth feedback through slabs. Negative past endpoints
correspond to empty input sets. -/
structure Feedback (I : V 4 → Tcr) (D : Drive) (h : ℝ) (u : Tube) (T : ℝ) : Prop where
  compatible (f) (smooth : Smooth (u.dom (T-h)) f) :
    ∀ᶠ z in 𝓝ˢ (u.dom T), ContDiffAt ℝ ∞ (D f) z ∧
      fderiv ℝ I z (Thread.X z) + (D f z).act (I z) = 0
  causal (f g) (smooth : Smooth (u.dom (T-h)) f)
      (smooth' : Smooth (u.dom (T-h)) g)
      (agree : f =ᶠ[𝓝ˢ (u.dom (T-h))] g) :
    D f =ᶠ[𝓝ˢ (u.dom T)] D g

def dx (z : V 4) : V 4 := fun i => pd i x z
def dt : V 4 := Pi.single 0 1

/-- Open safety region: threading, strict outflow on inner and
potential outer walls. -/
structure Safe (a r : ℝ) (z : V 4) (m : Mat 4 4) : Prop where
  thread : CEFE.Thread m (vel z)
  inner : x z = a → timelike (dx z ᵥ* m⁻¹)
  outer : x z ≤ r → timelike ((x z • dt - dx z) ᵥ* m⁻¹)

/-- Properties maintained through neighborhoods. -/
structure Solves (I : V 4 → Tcr) (d : V 4 → TAlg) (f : V 4 → Raw) (z : V 4) : Prop where
  smooth : ContDiffAt ℝ ∞ f z
  equation : unsplitAt f z 0 = 0
  gauge : applyT (vel z) (f z).A = d z
  fixed : (f z).I = I z

/-- Fixed data for continuation. -/
structure Problem where
  a : ℝ
  r : ℝ
  I : V 4 → Tcr
  drive : Drive
  start : V 4 → Raw

namespace Problem

/-- Candidate on a slab. -/
structure Candidate (P : Problem) (u : Tube) (T : ℝ) (f : V 4 → Raw) : Prop where
  near : ∀ᶠ z in 𝓝ˢ (u.dom T), Solves P.I (P.drive f) f z
  safe : ∀ z ∈ u.dom T, Safe P.a P.r z (f z).cof
  base : f =ᶠ[𝓝ˢ (u.dom 0)] P.start

/-- A priori bound on one truncation scale:

* A closed safety certificate and
* through-order-19 sup bounds on the connection,

both for all candidates through any positive time up to the scale.
-/
def Bound (P : Problem) (u : Tube) (T : ℝ) : Prop :=
  ∃ S : Set (V 4 × Frm TAlg), IsClosed S ∧
    (∀ z ∈ u.dom T, ∀ A, (z, A) ∈ S → Safe P.a P.r z (legsMat (legs A))) ∧
    ∃ C, ∀ s ∈ Ioc 0 T, ∀ f, P.Candidate u s f →
      ∀ z ∈ u.dom s, (z, (f z).A) ∈ S ∧
        jnorm 19 (fun w => (f w).A) z ≤ C

structure Ready (P : Problem) (h : ℝ) : Prop where
  delay : 0 < h
  feedback (u T) : Fits P.a P.r u T → Feedback P.I P.drive h u T
  scale (u T) : Fits P.a P.r u T →
    ∀ᶠ z in 𝓝ˢ (u.dom T), ContDiffAt ℝ ∞ P.I z ∧ (P.I z).Ω ≠ 0
  initial (u) : Fits P.a P.r u 0 → P.Candidate u 0 P.start
  bound (u T) : Fits P.a P.r u T → P.Bound u T

end Problem

class API : Prop where
  continue_all (P : Problem) (h : ℝ) (ready : P.Ready h) :
    ∃ f, ∀ u T, Fits P.a P.r u T → P.Candidate u T f

/-! ## Elementary truncation properties -/

variable {a r : ℝ} {u : Tube} {T : ℝ}

lemma Fits.mono (hu : Fits a r u T) {s} (hs : s ∈ Icc 0 T) : Fits a r u s :=
  ⟨hu.good.mono hs, hu.inner, (hu.good.b_mono hs.2).trans hu.outer⟩

lemma Fits.zero (hu : Fits a r u T) : Fits a r u 0 := hu.mono hu.good.zero_mem

lemma fits_small (ha : a ∈ Icc 0.5 0.66) (hr : 0 < r) (hT : 0 ≤ T)
    {c} (hc : 0 < c) :
    ∃ u, Fits a r u T ∧ u.b T < c := by
  have h : 0 < min c (min 0.1 r) := by positivity
  obtain ⟨d, pos, lt⟩ := exists_between h
  let u : Tube := ⟨a, d / Real.exp T⟩
  have eq : u.b T = d := div_mul_cancel₀ d (Real.exp_pos T).ne'
  rw [← eq, lt_min_iff, lt_min_iff] at lt
  exact ⟨u, ⟨⟨div_pos pos (Real.exp_pos _), hT, ha, lt.2.1.le⟩, rfl, lt.2.2.le⟩, lt.1⟩
lemma exists_fits (ha : a ∈ Icc 0.5 0.66) (hr : 0 < r)
    {z : V 4} (ht : z 0 ∈ Icc 0 T) (hx : x z ∈ Ioc 0 a) :
    ∃ u, Fits a r u T ∧ z ∈ u.dom T := by
  obtain ⟨u, hu, h⟩ := fits_small ha hr (ht.1.trans ht.2) hx.1
  exact ⟨u, hu, ht, (hu.good.b_mono ht.2).trans h.le, hx.2.trans hu.inner.ge⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Local
