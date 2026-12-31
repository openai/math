module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.PhysicalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Scattering

import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Linear

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

open Filter
open scoped Topology ContDiff

/-- Two canonical pairs. -/
abbrev Quad := Pair × Pair

def form4 : Symp.Bil Quad := portForm 2

def area (f : Pair → Quad) (z : Pair) : ℝ :=
  form4 (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1))

/-- Simple zero along the first axis; used for smooth parametrizations. -/
structure Crease (f : Pair → Quad) (t : ℝ) : Prop where
  inj : Function.Injective (fderiv ℝ f (t, 0))
  zero : area f (t, 0) = 0
  simple : deriv (fun s => area f (s, 0)) t ≠ 0

/-- Planar passage with crease. Parameters: two surface parameters and
the bindings. In particular we don't just demand certain jet conditions at a
fixed pair of bindings; we retain full crossed-binding variation. -/
structure Wrinkle (S : Station) (j : ℝ) (x y : Quad → Port 2) (t : ℝ) : Prop where
  path : PortPath S.main S.main (fun _ => S.m) (fun _ => S.h) (fun _ => j) x y (𝓝 ((t, 0), 0))
  src_cd : ∀ᶠ z in 𝓝 ((t, 0), 0), ContDiffAt ℝ ∞ x z
  dst_cd : ∀ᶠ z in 𝓝 ((t, 0), 0), ContDiffAt ℝ ∞ y z
  src_bind : ∀ᶠ z in 𝓝 ((t, 0), 0), (x z).2.1 = z.2.1
  dst_bind : ∀ᶠ z in 𝓝 ((t, 0), 0), (y z).2.1 = z.2.2
  crease : Crease (fun z => x (z, 0)) t

/-- A wrinkle with both centers in a prescribed set. -/
def Wrinkled (S : Station) (j : ℝ) (A : Set Pair) : Prop :=
  ∃ x y t, Wrinkle S j x y t ∧ (x ((t, 0), 0)).1 ∈ A ∧ (y ((t, 0), 0)).1 ∈ A

/-- Wrinkles with power-small centers. -/
def Small (S : Station) (σ : ℕ → ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in atTop, Wrinkled S (σ n) {x | ‖x‖ ^ d < σ n}

open Symp

lemma symp_form4 : IsSymp form4 := isSymp_portForm 2

lemma form4_det (A : Pair →L[ℝ] Quad) (u v) :
    form4 (A u) (A v) = canon ℝ u v * form4 (A (1, 0)) (A (0, 1)) := by
  let B := pull form4 A
  rw [← pull_apply, ← pull_apply, canon_real_apply]
  change B u v = _ * B (1, 0) (0, 1)
  have h : IsSkew B := symp_form4.skew.pull A
  rcases u with ⟨_, _⟩
  rcases v with ⟨_, _⟩
  vector [h]

lemma Crease.lag {t : ℝ} {f} (h : Crease f t) :
    IsLagrangian form4 (fderiv ℝ f (t, 0)).range := by
  refine symp_form4.isLagrangian_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine mem_orth.mpr ?_
    rintro _ ⟨u, rfl⟩
    refine (form4_det (fderiv ℝ f (t, 0)) u v).trans ?_
    change _ * area f (t, 0) = 0
    rw [h.zero, mul_zero]
  · rw [LinearMap.finrank_range_of_inj h.inj]
    simp [Quad]

lemma form4_apply (x y) : form4 x y = canon ℝ x.1 y.1 + canon ℝ x.2 y.2 :=
  prodForm_apply (canon ℝ) (canon ℝ) x y

lemma Crease.transfer {f g : Pair → Quad} {t : ℝ} (h : Crease f t)
    (inj : Function.Injective (fderiv ℝ g (t, 0))) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (eq : ∀ᶠ z in 𝓝 (t, 0), a * area f z = b * area g z) : Crease g t := by
  have tend : Tendsto (fun x => (x, (0 : ℝ))) (𝓝 t) (𝓝 (t, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have dz := eq.self_of_nhds
  rw [h.zero, mul_zero] at dz
  have de : (fun x => a * area f (x, 0)) =ᶠ[𝓝 t] fun x => b * area g (x, 0) :=
    tend.eventually eq
  have d := de.deriv_eq
  rw [deriv_const_mul_field, deriv_const_mul_field] at d
  refine ⟨inj, (mul_eq_zero.mp dz.symm).resolve_left hb, ?_⟩
  intro h0
  rw [h0, mul_zero] at d
  exact mul_ne_zero ha h.simple d

lemma Crease.congr {f g} {t : ℝ} (hf : Crease f t) (h : g =ᶠ[𝓝 (t, 0)] f) : Crease g t := by
  have ae : (fun s => area g (s, 0)) =ᶠ[𝓝 t] (fun s => area f (s, 0)) := by
    have tc : Tendsto (fun s => (s, (0 : ℝ))) (𝓝 t) (𝓝 (t, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [tc.eventually (h.fderiv (𝕜 := ℝ))] with z he
    dsimp only [area]
    rw [he]
  exact ⟨h.fderiv_eq (𝕜 := ℝ) ▸ hf.inj, ae.self_of_nhds.trans hf.zero, ae.deriv_eq ▸ hf.simple⟩

open Euler

/-- Family on one cut. -/
structure Lands (o : PFrame) (s : Side) (ε ρ j t : ℝ) (x : Pair × Quad → Quad) : Prop where
  analytic : AnalyticAt ℝ x ((t, 0), 0)
  stays : ∀ᶠ p in 𝓝 ((t, 0), 0), o.On ρ 0 j (x p) ∧
    ‖x p‖ < ε ∧ Scattering.Stays o s ε ρ j (x p)

/-- Bridge map, incoming to outgoing cut, extended to nearby parameters. -/
structure Bridge (m : Wedge) (ρ j : ℝ) (w : Quad) (b : Vars Quad → Quad) : Prop where
  analytic : AnalyticAt ℝ b (m, 0, j, w)
  flow : ∃ e : Vars Quad → Pair, AnalyticAt ℝ e (m, 0, j, w) ∧
    ∀ᶠ z in 𝓝 (m, 0, j, w),
      0 < (e z).1 ∧
      Hop z.1 z.2.1 ((Wedge.frame z.1).slice .past ρ z.2.1 z.2.2)
        ((Wedge.frame z.1).slice .future ρ z.2.1 (z.2.2.1, b z)) (e z)

/-- Inner crossing data. -/
structure Crossing (m : Wedge) (ε ρ j t : ℝ) (x y : Pair × Quad → Quad)
    (b : Vars Quad → Quad) : Prop where
  src : Lands m.frame .past ε ρ j t x
  dst : Lands m.frame .future ε ρ j t y
  bridge : Bridge m ρ j (x ((t, 0), 0)) b
  agrees : ∀ᶠ z in 𝓝 (t, 0), b (m, 0, j, x (z, 0)) = y (z, 0)
  mismatch : Function.Injective
    (fderiv ℝ (fun d => y ((t, 0), d) - b (m, 0, j, x ((t, 0), d))) 0)
  crease : Crease (fun z => x (z, 0)) t

def Crosses (m : Wedge) : Prop :=
  ∀ j > 0, ∀ ε > 0, ∀ᶠ ρ in atTop, ∃ t x y b, Crossing m ε ρ j t x y b

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
