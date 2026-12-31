module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Exponential
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreatCircle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limiting aperture

Xc4. A small tube of vertices and one aperture rule work uniformly for
all long spherical profiles. Here we solve the limiting clearance problem
and show that the approximation by the limiting sky law is uniform. We can
work with explicit angle formulas — the proof that actual rays achieve those
angles is separate.

* `sky`: signed angle in the limit as both profile length Y and
  horizon distance c tend to infinity.
* `score`: sector rule based only on predicting the angle at the E wall
  by that law. `aperture`: we can arrange angular clearance even given a
  target, for this rule. `cleared`: apply at levels approaching Y.
* `arc`: exact angle formula for the radial profile. Signed: multiply by σ
  (time direction) for actual angle. `arc_limit` gives C¹ convergence, also
  with the alternative scaling needed for crossing rank.
* `fine`: uniformly on long profiles, the angular maps have good precision,
  injectivity and rank properties; this includes joint detection of contact
  variations from the maps at level c in the two time directions.

In `sky` and aperture arguments x is the rail position in chamber coordinates.
In `impact`, `initial`, `arc` x is instead a **flat** similarity-space position;
at the rail this is chamber position divided by Y.

Also includes the rotation calculus used in the crossing formulas (`spin`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact

set_option autoImplicit false
public section
noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix FastInstances FastInstances.Normed

section

/-! ## Cross products and rotations -/

variable {k : ℕ∞ω}

private def skew : V 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    crossProduct)

lemma contDiff_cross : ContDiff ℝ k (fun p : V 3 × V 3 => p.1 ⨯₃ p.2) :=
  (skew.contDiff.comp contDiff_fst).clm_apply contDiff_snd

lemma tendsto_cross {ι : Type*} {l : Filter ι} {f g : ι → V 3} {x y : V 3}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun z => f z ⨯₃ g z) l (𝓝 (x ⨯₃ y)) := by
  have d := ((contDiff_cross (k := 1)).continuous.tendsto (x, y)).comp (hf.prodMk_nhds hg)
  exact d

lemma hasDerivAt_cross {f g : ℝ → V 3} {t : ℝ} {x y : V 3}
    (hf : HasDerivAt f x t) (hg : HasDerivAt g y t) :
    HasDerivAt (fun z => f z ⨯₃ g z) (x ⨯₃ g t + f t ⨯₃ y) t :=
  (skew.hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg

lemma smul_cross (a : ℝ) (x y : V 3) : (a • x) ⨯₃ y = a • (x ⨯₃ y) := by
  rw [map_smul]
  rfl

lemma zero_cross (y : V 3) : 0 ⨯₃ y = 0 := by rw [map_zero]; rfl

namespace Rotation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X →L[ℝ] X)

private def turn (x : X) : X →L[ℝ] X := NormedSpace.exp (A x)

private lemma zero (y : X) : turn A 0 y = y := by
  rw [turn, map_zero, NormedSpace.exp_zero]
  rfl

variable [CompleteSpace X]

private lemma smooth : ContDiff ℝ k (turn A) :=
  ContDiff.comp (g := NormedSpace.exp) (contDiff_iff_contDiffAt.mpr fun x =>
    (NormedSpace.exp_analytic x).contDiffAt) A.contDiff

private lemma both : ContDiff ℝ k (fun p : X × X => turn A p.1 p.2) :=
  ((smooth A).comp contDiff_fst).clm_apply contDiff_snd

private lemma turn_turn (a b : ℝ) (x y : X) :
    turn A (a • x) (turn A (b • x) y) = turn A ((a + b) • x) y := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (X →L[ℝ] X)
  rw [turn, turn, turn, add_smul, map_add, map_smul, map_smul,
    NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]
  rfl

private lemma turn_deriv (a : ℝ) (x : X) :
    HasDerivAt (fun t : ℝ => turn A (t • x)) (turn A (a • x) * A x) a := by
  simp only [turn, map_smul]
  exact hasDerivAt_exp_smul_const (A x) a

private lemma spin_orbit (a : ℝ) (x y : X) :
    HasDerivAt (fun t : ℝ => turn A (t • x) y) (A x (turn A (a • x) y)) a := by
  have d : HasDerivAt (fun t : ℝ => turn A (t • x)) (A x * turn A (a • x)) a := by
    simp only [turn, map_smul]
    exact hasDerivAt_exp_smul_const' (A x) a
  exact (d.clm_apply (hasDerivAt_const a y)).congr_deriv (by rw [map_zero, add_zero]; rfl)

private lemma hasDerivAt_spin {f : ℝ → ℝ} {g : ℝ → X} {a t : ℝ} {y : X}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g y t) (x : X) :
    HasDerivAt (fun s => turn A (f s • x) (g s)) (turn A (f t • x) (a • (A x (g t)) + y)) t := by
  exact (((turn_deriv A _ x).scomp t hf).clm_apply hg).congr_deriv (by
    rw [map_add, map_smul]; rfl)

private lemma spin_deriv_zero : HasFDerivAt (turn A) A 0 := by
  have h := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := X →L[ℝ] X)
  rw [← A.map_zero] at h
  exact h.comp 0 A.hasFDerivAt

private lemma spin_linear {f g : ℝ → X} {t : ℝ} {x y : X}
    (hf : HasDerivAt f x t) (hg : HasDerivAt g y t) (e : f t = 0) :
    HasDerivAt (fun s => turn A (f s) (g s)) (A x (g t) + y) t := by
  exact (((spin_deriv_zero A).comp_hasDerivAt_of_eq _ hf e.symm).clm_apply hg).congr_deriv
    (by rw [Function.comp_apply, e, zero])

end Rotation

-- Keep the CLM implementation opaque for build performance.

private opaque model : {f : V 3 → V 3 → V 3 // f = fun x y => Rotation.turn skew x y} :=
  ⟨_, rfl⟩

/-- Rotate by a vector (angle-axis encoding). -/
def spin : V 3 → V 3 → V 3 := model.val

private lemma definition_spin : spin = fun x y => Rotation.turn skew x y :=
  model.property

lemma spin_zero (y : V 3) : spin 0 y = y := by
  rw [definition_spin]
  exact Rotation.zero skew y

lemma spin_smul (x : V 3) (a : ℝ) (y : V 3) : spin x (a • y) = a • spin x y := by
  rw [definition_spin]
  exact (Rotation.turn skew x).map_smul ..

lemma contDiff_spin : ContDiff ℝ k (fun p : V 3 × V 3 => spin p.1 p.2) := by
  rw [definition_spin]
  exact Rotation.both skew

lemma tendsto_spin {ι : Type*} {l : Filter ι} {f g : ι → V 3} {x y : V 3}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun z => spin (f z) (g z)) l (𝓝 (spin x y)) := by
  have d := ((contDiff_spin (k := 1)).continuous.tendsto (x, y)).comp (hf.prodMk_nhds hg)
  exact d

lemma spin_spin (a b : ℝ) (x y : V 3) :
    spin (a • x) (spin (b • x) y) = spin ((a + b) • x) y := by
  rw [definition_spin]
  exact Rotation.turn_turn skew ..

lemma spin_spin_neg (x y : V 3) : spin x (spin (-x) y) = y := by
  simpa [spin_zero] using spin_spin 1 (-1) x y

lemma spin_orbit (a : ℝ) (x y : V 3) :
    HasDerivAt (fun t : ℝ => spin (t • x) y) (x ⨯₃ spin (a • x) y) a := by
  rw [definition_spin]
  exact Rotation.spin_orbit skew ..

/-- Rotation derivative with fixed axis and varying angle and operand. -/
lemma hasDerivAt_spin {f : ℝ → ℝ} {g : ℝ → V 3} {a t : ℝ} {y : V 3}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g y t) (x : V 3) :
    HasDerivAt (fun s => spin (f s • x) (g s)) (spin (f t • x) (a • (x ⨯₃ g t) + y)) t := by
  rw [definition_spin]
  exact Rotation.hasDerivAt_spin skew hf hg x

lemma spin_linear {f g : ℝ → V 3} {t : ℝ} {x y : V 3}
    (hf : HasDerivAt f x t) (hg : HasDerivAt g y t) (e : f t = 0) :
    HasDerivAt (fun s => spin (f s) (g s)) (x ⨯₃ g t + y) t := by
  rw [definition_spin]
  exact Rotation.spin_linear skew hf hg e

lemma spin_dot (x y z : V 3) : spin x y ⬝ᵥ spin x z = y ⬝ᵥ z := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => spin (s • x) y ⬝ᵥ spin (s • x) z) 0 t := by
    refine ((spin_orbit t x y).dotProduct (spin_orbit t x z)).congr_deriv ?_
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      ← cross_anticomm (w := _), dotProduct_neg, add_neg_cancel]
  simpa only [one_smul, zero_smul, spin_zero] using is_const_of_deriv_eq_zero
    (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0

lemma rad_spin (x y : V 3) : rad (spin x y) = rad y := by rw [rad, spin_dot]; rfl

/-! ## The limiting sky law -/

/-- For a vertex at spatial position `x` and launch direction `n`, the signed
endpoint angle after traversing a signed fraction `a` of the full length,
in the long-profile limit. In particular `a = 1` predicts the angle
at the E wall.

The law is a rotation: small angular momentum per unit energy, asymptotic
to `(x × n)/Y`, gives a finite rotation over length `a*Y`.
-/
@[expose] def sky (a : ℝ) (x n : V 3) : V 3 :=
  spin (a • (x ⨯₃ n)) n

lemma sky_origin (a : ℝ) (n : V 3) : sky a 0 n = n := by
  rw [sky, zero_cross, smul_zero, spin_zero]

lemma sky_zero (x n : V 3) : sky 0 x n = n := by
  rw [sky, zero_smul, spin_zero]

lemma contDiff_sky : ContDiff ℝ k (fun p : ℝ × V 3 × V 3 => sky p.1 p.2.1 p.2.2) :=
  contDiff_spin.comp ((contDiff_fst.smul (contDiff_cross.comp contDiff_snd)).prodMk
    contDiff_snd.snd)

lemma tendsto_sky {ι : Type*} {l : Filter ι} {r : ι → ℝ} {u v : ι → V 3}
    {a : ℝ} {x n : V 3} (hr : Tendsto r l (𝓝 a)) (hu : Tendsto u l (𝓝 x))
    (hv : Tendsto v l (𝓝 n)) :
    Tendsto (fun t => sky (r t) (u t) (v t)) l (𝓝 (sky a x n)) :=
  tendsto_spin (hr.smul (tendsto_cross hu hv)) hv

/-- Linearization on the central rail. The pair of the two maps with
`a = 1` and `a = -1` detects all variations on the contact plane. -/
lemma fderiv_sky (a : ℝ) (n v w : V 3) :
    fderiv ℝ (Function.uncurry (sky a)) (0, n) (v, w) = a • (v ⨯₃ n ⨯₃ n) + w := by
  have hd := ((contDiff_sky (k := 1)).comp
    (contDiff_const (c := a) |>.prodMk contDiff_id)).contDiffAt (x := (0, n))
    |>.differentiableAt_one.hasFDerivAt
  have X (b : V 3) : HasDerivAt (fun t : ℝ => t • b) b 0 :=
    ((hasDerivAt_id' 0).smul_const b).congr_deriv (one_smul _ _)
  have N := (X w).const_add n
  have d := hd.comp_hasDerivAt_of_eq _ ((X v).prodMk N)
    (by rw [zero_smul, zero_smul, add_zero])
  refine d.unique ?_
  have l := spin_linear ((hasDerivAt_cross (X v) N).const_smul a) N
    (by rw [Pi.smul_apply, zero_smul, zero_cross, smul_zero])
  rw [zero_smul, zero_smul, add_zero, zero_cross, add_zero, smul_cross] at l
  exact l

/-- Clearance from the two bad angles. -/
@[expose] def buffer (pole z : V 3) := min (rad (z - pole)) (rad (z + pole))

lemma buffer_pos (pole z : V 3) :
    0 < buffer pole z ↔ z ≠ pole ∧ z ≠ -pole := by
  rw [buffer, lt_min_iff, rad_pos_iff, rad_pos_iff, sub_ne_zero,
    ← sub_ne_zero (a := z) (b := -pole),
    sub_neg_eq_add]

lemma continuous_buffer (pole : V 3) : Continuous (buffer pole) :=
  (continuous_rad.comp (continuous_id.sub continuous_const)).min
    (continuous_rad.comp (continuous_id.add continuous_const))

private lemma finite_hit {ι : Type*} {l : Filter ι} {f : ι → V 3} {z pole : V 3}
    (hf : Tendsto f l (𝓝 z)) (h : ∀ᶠ t in l, buffer pole (f t) ≤ 0) :
    ∀ᶠ t in l, f t = z := by
  have finite (q : V 3) : ∀ᶠ t in l, f t = q → f t = z := by
    by_cases e : z = q
    · exact .of_forall (fun _ e' => e'.trans e.symm)
    · exact (hf.eventually (eventually_ne_nhds e)).mono fun _ h e' => False.elim (h e')
  filter_upwards [h, finite pole, finite (-pole)] with t ht h₁ h₂
  by_contra e
  exact ht.not_gt ((buffer_pos ..).mpr ⟨e ∘ h₁, e ∘ h₂⟩)

/-- If a short rotation hits one of the bad angles for all small
nonzero parameters, its generator vanishes at the starting point. -/
private lemma small_flight {u : ℝ → V 3} {w θ pole : V 3}
    (hu : Tendsto u (𝓝[≠] 0) (𝓝 w))
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), buffer pole (spin (t • u t) θ) ≤ 0) :
    w ⨯₃ θ = 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • u t) w 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine hu.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_module, zero_smul, sub_zero, sub_zero, inv_smul_smul₀ ht]
  have ds := spin_linear hd (hasDerivAt_const 0 θ) (zero_smul _ _)
  rw [add_zero] at ds
  have c := ds.continuousAt.tendsto
  rw [zero_smul, spin_zero] at c
  have hz := finite_hit (c.mono_left nhdsWithin_le_nhds) h
  refine ds.unique ((hasDerivAt_const 0 θ).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_nhdsWithin_iff.mp hz] with t ht
  by_cases e : t = 0
  · rw [e, zero_smul, spin_zero]
  · exact ht e

/-! ## Limiting obstructions

Suppose we are choosing a rail displacement to clear two bad angles at the
wall, subject to an incidence prescribed near the head or anywhere up to the
first horizon. The following rules operate **before** shooting: they ensure
clearance for *all* candidate launch directions.
-/

/-- As rail displacements tend to zero, candidate directions giving
angle `θ` must tend to `θ`. -/
private lemma aim_limit {ι : Type*} {l : Filter ι} {x n : ι → V 3} {a : ℝ} {θ : V 3}
    (hx : Tendsto x l (𝓝 0))
    (hn : ∀ᶠ i in l, rad (n i) = 1 ∧ sky a (x i) (n i) = θ) :
    Tendsto n l (𝓝 θ) := by
  intro U hU
  have unif : ∀ᶠ i in l, ∀ v ∈ {v : V 3 | rad v = 1}, sky a (x i) v = θ → v ∈ U := by
    refine (isCompact_rad_eq 1).eventually_all fun v _ => ?_
    by_cases e : v = θ
    · subst v
      exact (tendsto_snd.eventually hU).mono fun _ h _ => h
    · have ht := tendsto_sky (tendsto_const_nhds (x := a)) (hx.comp tendsto_fst)
        (tendsto_snd (g := 𝓝 v))
      rw [sky_origin] at ht
      exact (ht.eventually_ne e).mono fun _ h e => False.elim (h e)
  change ∀ᶠ i in l, n i ∈ U
  filter_upwards [hn, unif] with i hi hu
  exact hu _ hi.1 hi.2

/-- For a prescribed angular target at fraction `a ≠ 1`, the angle at fraction
one can be moved off the bad angles by a small transverse rail displacement.

Indeed, at the central rail the launch direction must be the target itself;
departure between target and wall angles then has nonzero first-order change.
-/
private lemma mobile {ρ a : ℝ} {θ : V 3} (hρ : 0 < ρ) (ha : a ≠ 1)
    (hθ : rad θ = 1) (pole : V 3) :
    ∃ x, rad x ∈ Ioo 0 ρ ∧
      ∀ n, rad n = 1 → sky a x n = θ → 0 < buffer pole (sky 1 x n) := by
  by_contra! fail
  obtain ⟨v, hv, hperp⟩ := GreatCircle.orthogonal (by decide : 2 ≤ 3) θ
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∃ n, rad n = 1 ∧ sky a (t • v) n = θ ∧
      buffer pole (sky 1 (t • v) n) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (neg_lt_zero.mpr hρ) hρ)] with t ht ht'
    exact fail _ (by rw [rad_smul, hv, mul_one]; exact ⟨abs_pos.mpr ht, abs_lt.mpr ht'⟩)
  obtain ⟨n, hn⟩ := ev.choice
  have hx : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    rw [show (𝓝 0) = 𝓝 ((0:ℝ) • v) by rw [zero_smul]]
    exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul tendsto_const_nhds)
  have tend := aim_limit (a := a) (θ := θ) (n := n) hx (hn.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hw : Tendsto (fun t => (1-a) • (v ⨯₃ n t)) (𝓝[≠] 0) (𝓝 ((1-a) • (v ⨯₃ θ))) :=
    tendsto_const_nhds.smul (tendsto_cross tendsto_const_nhds tend)
  have hz : ((1-a) • (v ⨯₃ θ)) ⨯₃ θ = 0 := by
    apply small_flight (pole := pole) hw
    filter_upwards [hn] with t ht
    rw [← ht.2.1, sky, smul_comm t, ← smul_cross, spin_spin, sub_add_cancel]
    exact ht.2.2
  rw [smul_cross, smul_eq_zero] at hz
  have hz := hz.resolve_left (sub_ne_zero.mpr (Ne.symm ha))
  rw [cross_cross_eq_smul_sub_smul, dotProduct_comm, hperp, rad_eq_one.mp hθ, zero_smul,
    one_smul, sub_eq_zero] at hz
  rw [← hz, rad_zero] at hv
  exact zero_ne_one hv

/-- For targets in the flat head the limiting law fixing the launch direction
is instead the direction from rail to target. The target is compactified:
`z` can represent points at infinity when `u = 0`, and the time orientation
is absorbed in `(u, z)`. -/
private lemma nearby {ρ u : ℝ} {z : V 3} (hρ : 0 < ρ) (hz : |u| + rad z = 1)
    (pole : V 3) :
    ∃ x, rad x ∈ Ioo 0 ρ ∧ z - u • x ≠ 0 ∧
      ∀ n, rad n = 1 → z - u • x = rad (z - u • x) • n →
      0 < buffer pole (sky 1 x n) := by
  by_cases hu : u = 0
  · subst u
    rw [abs_zero, zero_add] at hz
    obtain ⟨x, hx, h⟩ := mobile hρ zero_ne_one hz pole
    refine ⟨x, hx, ?_⟩
    rw [zero_smul, sub_zero, hz]
    exact ⟨rad_pos_iff.mp (hz.symm ▸ zero_lt_one), fun n hn e => h n hn (by rw [sky_zero,
      e, one_smul])⟩
  -- First choose a radial configuration in the open range of rail choices.
  obtain ⟨v, hv, ev⟩ : ∃ v, rad v = 1 ∧ rad z • v = z := by
    by_cases e : z = 0
    · obtain ⟨v, hv, _⟩ := GreatCircle.orthogonal (by decide : 2 ≤ 3) z
      exact ⟨v, hv, by rw [e, rad_zero, zero_smul]⟩
    · exact ⟨dir z, rad_dir e, rad_smul_dir z⟩
  obtain ⟨w, hw, hw'⟩ := GreatCircle.orthogonal (by decide : 2 ≤ 3) v
  let c : GreatCircle 3 := ⟨v, w, hv, hw, hw'⟩
  let L := rad z + |u| * (ρ/2)
  have pos : 0 < L :=
    add_pos_of_nonneg_of_pos (rad_nonneg _) (mul_pos (abs_pos.mpr hu) (half_pos hρ))
  -- Vary the candidate direction around the great circle, moving the rail
  -- point to keep displacement length L.
  let X (t : ℝ) := u⁻¹ • (z - L • c.pos t)
  have length : rad (X 0) = ρ/2 := by
    have g : z - L • c.pos 0 = - ((|u| * (ρ/2)) • v) := by
      rw [c.pos_zero]
      change z - (rad z + _) • v = _
      rw [add_smul, ev, sub_add_cancel_left]
    rw [show X 0 = _ from rfl, rad_smul, g, rad_neg, rad_smul, abs_inv, hv, mul_one,
      abs_of_nonneg (mul_nonneg (abs_nonneg u) (half_pos hρ).le),
      inv_mul_cancel_left₀ (abs_ne_zero.mpr hu)]
  let θ (t : ℝ) := sky 1 (X t) (c.pos t)
  have cx : ContDiff ℝ ω X :=
    (contDiff_const (c := u⁻¹)).smul ((contDiff_const (c := z)).sub
      ((contDiff_const (c := L)).smul c.contDiff_pos))
  have smooth : ContDiff ℝ ω θ :=
    contDiff_sky.comp (contDiff_const.prodMk (cx.prodMk c.contDiff_pos))
  by_contra! fail
  have fixed : θ =ᶠ[𝓝 0] fun _ => θ 0 := by
    apply finite_hit (pole := pole) (smooth.continuous.tendsto _)
    have ht : ∀ᶠ t in 𝓝 (0 : ℝ), rad (X t) ∈ Ioo 0 ρ :=
      (continuous_rad.comp cx.continuous).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (show rad (X 0) ∈ Ioo 0 ρ from
          length.symm ▸ ⟨half_pos hρ, half_lt_self hρ⟩))
    filter_upwards [ht] with t ht
    have disp : z - u • X t = L • c.pos t := by
      rw [show X t = _ from rfl, smul_inv_smul₀ hu, sub_sub_cancel]
    have size : rad (z - u • X t) = L := by
      rw [disp, rad_smul, c.rad_pos, mul_one, abs_of_pos pos]
    obtain ⟨n, -, e, bad⟩ := fail (X t) ht (rad_pos_iff.mp (size.symm ▸ pos))
    rw [size, disp] at e
    rwa [← smul_right_injective _ pos.ne' e] at bad
  -- Analytic continuation would force equality for antipodal directions,
  -- both giving angle precisely the radial direction used.
  have aligned (t : ℝ) (e : z ⨯₃ c.pos t = 0) : θ t = c.pos t := by
    unfold θ X
    rw [sky, smul_cross, map_sub, LinearMap.sub_apply, smul_cross, cross_self, e,
      smul_zero, sub_zero, smul_zero, smul_zero, spin_zero]
  have collinear : z ⨯₃ c.x = 0 := by
    change z ⨯₃ v = 0
    rw [← ev, smul_cross, cross_self, smul_zero]
  have eq : θ Real.pi = θ 0 := smooth.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_univ (mem_univ 0) fixed (mem_univ _)
  rw [aligned _ (by rw [c.pos_pi, map_neg, collinear, neg_zero]),
    aligned 0 (by rw [c.pos_zero, collinear]), c.pos_pi, c.pos_zero] at eq
  exact rad_pos_iff.mp (hv.symm ▸ zero_lt_one) (neg_eq_self.mp eq)

/-! ## Choosing a fixed sector rule -/

/-- Score for the aperture. Positive scores promise angular clearance
at walls near the double. -/
@[expose] def score (pole : V 3) (gap : ℝ) (x n : V 3) :=
  buffer pole (sky 1 x n) - 3 * gap

section
variable {ι : Type*} {l : Filter ι}

private lemma tendsto_buffer {f : ι → V 3} {x : V 3} (pole : V 3)
    (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => buffer pole (f i)) l (𝓝 (buffer pole x)) :=
  ((continuous_buffer pole).tendsto x).comp hf

private lemma tendsto_score {gap : ι → ℝ} {x n : ι → V 3} {g : ℝ} {u v : V 3}
    (pole : V 3) (hg : Tendsto gap l (𝓝 g)) (hx : Tendsto x l (𝓝 u))
    (hn : Tendsto n l (𝓝 v)) :
    Tendsto (fun i => score pole (gap i) (x i) (n i)) l (𝓝 (score pole g u v)) :=
  (tendsto_buffer pole (tendsto_sky tendsto_const_nhds hx hn)).sub
    (tendsto_const_nhds.mul hg)

lemma continuous_score (pole : V 3) (gap : ℝ) :
    Continuous (Function.uncurry (score pole gap)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_score pole tendsto_const_nhds continuousAt_fst continuousAt_snd

private lemma tends_rad {f : ι → V 3} {x : V 3} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => rad (f i)) l (𝓝 (rad x)) :=
  (continuous_rad.tendsto _).comp hf

end

variable {pole : V 3} {ρ δ gap s : ℝ}

/-- Bounds leaving a `gap` tolerance for replacing predicted sky angles
by actual ones. `δ` records the fraction of profile length between I and E
horizons. `s` in the flat incidence test is the reciprocal length. -/
structure Aperture (pole : V 3) (δ ρ gap : ℝ) : Prop where
  safe : ∀ x, rad x ≤ ρ → ∀ n, rad n = 1 → 0.000001 ≤ buffer pole n →
    0 < score pole gap x n
  far : ∀ a ∈ Icc (-1) (1 - min δ (1/2)), ∀ θ, rad θ = 1 →
    ∃ x, rad x ∈ Ioo 0 ρ ∧ ∀ n, rad n = 1 → rad (θ - sky a x n) ≤ gap →
      0 < score pole gap x n
  near : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, |σ| = 1 → ∀ B,
    ∃ x, rad x ∈ Ioo 0 ρ ∧ ∀ n, rad n = 1 → ∀ t : ℝ, 0 ≤ σ * t →
      B - s • x = t • (n + s • x) → 0 < score pole gap x n ∧ t ≠ 0

private lemma score_zero (x n : V 3) :
    score pole 0 x n = buffer pole (sky 1 x n) := by
  rw [score, mul_zero, sub_zero]

private lemma small_tube (pole : V 3) :
    ∀ᶠ ρ : ℝ in 𝓝 0, ∀ᶠ gap in 𝓝 (0 : ℝ),
      ∀ x, rad x ≤ ρ → ∀ n, rad n = 1 → 0.000001 ≤ buffer pole n →
        0 < score pole gap x n := by
  have ev : ∀ᶠ p in 𝓝 0 ×ˢ 𝓝 0, ∀ n ∈ {n : V 3 | rad n = 1},
      0.000001 ≤ buffer pole n → 0 < score pole p.2 p.1 n := by
    refine (isCompact_rad_eq 1).eventually_all fun n _ => ?_
    have d : Tendsto (fun q => score pole q.1.2 q.1.1 q.2 - buffer pole q.2)
        ((𝓝 0 ×ˢ 𝓝 0) ×ˢ 𝓝 n) (𝓝 (score pole 0 0 n - buffer pole n)) :=
      (tendsto_score pole (tendsto_snd.comp tendsto_fst) (tendsto_fst.comp tendsto_fst)
        tendsto_snd).sub (tendsto_buffer pole tendsto_snd)
    rw [score_zero, sky_origin, sub_self] at d
    filter_upwards [d.eventually (lt_mem_nhds (by norm_num : (-0.000001 : ℝ) < 0))] with q h b
    change -0.000001 < _ - _ at h
    linarith only [h, b]
  obtain ⟨U, hU, V, hV, hu⟩ := mem_prod_iff.mp ev
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [gt_mem_nhds hr] with ρ hρ
  filter_upwards [hV] with gap hg x hx
  refine @hu (x, gap) ⟨h (Metric.mem_ball.mpr ?_), hg⟩
  rw [dist_zero_right]
  exact (norm_le_rad x).trans_lt (hx.trans_lt hρ)

private lemma far_uniform (pole : V 3) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∀ᶠ gap in 𝓝 (0 : ℝ), ∀ p ∈ Icc (-1) (1 - min δ (1/2)) ×ˢ {θ : V 3 | rad θ = 1},
      ∃ x, rad x ∈ Ioo 0 ρ ∧ ∀ n, rad n = 1 →
        rad (p.2 - sky p.1 x n) ≤ gap → 0 < score pole gap x n := by
  refine (isCompact_Icc.prod (isCompact_rad_eq 1)).eventually_all fun p hp => ?_
  have lt : p.1 < 1 :=
    hp.1.2.trans_lt (sub_lt_self _ (lt_min hδ (by norm_num)))
  obtain ⟨x, hx, h⟩ := mobile hρ lt.ne hp.2 pole
  suffices ev : ∀ᶠ q in 𝓝 0 ×ˢ 𝓝 p, ∀ n ∈ {n | rad n = 1},
      rad (q.2.2 - sky q.2.1 x n) ≤ q.1 → 0 < score pole q.1 x n from
    ev.mono fun _ h => ⟨x, hx, h⟩
  refine (isCompact_rad_eq 1).eventually_all fun n hn => ?_
  let l := (𝓝 (0 : ℝ) ×ˢ 𝓝 p) ×ˢ 𝓝 n
  have tp : Tendsto (fun q => q.1.2) l (𝓝 p) := tendsto_snd.comp tendsto_fst
  have tg : Tendsto (fun q => q.1.1) l (𝓝 0) := tendsto_fst.comp tendsto_fst
  by_cases e : p.2 = sky p.1 x n
  · have good : 0 < score pole 0 x n := score_zero x n ▸ h n hn e.symm
    exact ((tendsto_score pole tg (tendsto_const_nhds (x := x)) tendsto_snd).eventually
      (lt_mem_nhds good)).mono fun _ h _ => h
  · have d := tends_rad (tp.snd_nhds.sub
      (tendsto_sky tp.fst_nhds (tendsto_const_nhds (x := x)) tendsto_snd))
    have ev := tg.eventually_lt d (rad_pos_iff.mpr (sub_ne_zero.mpr e))
    exact ev.mono fun _ h h' => False.elim (h.not_ge h')

/-- Closed test containing all positively aligned pairs, and capturing
alignment when neither entry vanishes. -/
private def aligned (x y : V 3) :=
  rad y • x = rad x • y

private lemma aligned_smul {t : ℝ} (ht : 0 ≤ t) (x : V 3) :
    aligned (t • x) x := by
  rw [aligned, smul_smul, rad_smul, abs_of_nonneg ht, mul_comm]

private def OffsetTest (pole : V 3) (ρ gap s : ℝ) (u : ℝ × V 3) :=
  ∃ x, rad x ∈ Ioo 0 ρ ∧ u.2 - u.1 • x ≠ 0 ∧ ∀ n, rad n = 1 →
    aligned (u.2 - u.1 • x) (n + s • x) → 0 < score pole gap x n

private lemma compact_offset : IsCompact {u : ℝ × V 3 | |u.1| + rad u.2 = 1} := by
  refine ((isCompact_Icc (a := -1) (b := 1)).prod (isCompact_rad_le 1)).of_isClosed_subset
    (isClosed_eq (continuous_fst.abs.add (continuous_rad.comp continuous_snd))
      continuous_const) ?_
  intro x (hx : |x.1| + rad x.2 = 1)
  exact ⟨abs_le.mp ((le_add_of_nonneg_right (rad_nonneg _)).trans_eq hx),
    (le_add_of_nonneg_left (abs_nonneg _)).trans_eq hx⟩

/-- Uniform access for the perturbed near-target test. -/
private lemma offset (pole : V 3) (hρ : 0 < ρ) :
    ∀ᶠ p in 𝓝 0 ×ˢ 𝓝 0, ∀ u ∈ {u : ℝ × V 3 | |u.1| + rad u.2 = 1},
      OffsetTest pole ρ p.1 p.2 u := by
  refine compact_offset.eventually_all fun u hu => ?_
  obtain ⟨x, hx, hne, h⟩ := nearby hρ hu pole
  let l := (𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : ℝ)) ×ˢ 𝓝 u
  have tu : Tendsto Prod.snd l (𝓝 u) := tendsto_snd
  have disp := tu.snd_nhds.sub (tu.fst_nhds.smul (tendsto_const_nhds (x := x)))
  suffices ev : ∀ᶠ p in l, ∀ n ∈ {n | rad n = 1},
      aligned (p.2.2 - p.2.1 • x) (n + p.1.2 • x) → 0 < score pole p.1.1 x n from
    ((disp.eventually_ne hne).and ev).mono fun _ h => ⟨x, hx, h.1, h.2⟩
  refine (isCompact_rad_eq 1).eventually_all fun n hn => ?_
  by_cases e : u.2 - u.1 • x = rad (u.2 - u.1 • x) • n
  · have good : 0 < score pole 0 x n := score_zero x n ▸ h n hn e
    have tg : Tendsto (fun q => q.1.1.1) (l ×ˢ 𝓝 n) (𝓝 0) :=
      (tendsto_fst.comp tendsto_fst).comp tendsto_fst
    exact ((tendsto_score pole tg (tendsto_const_nhds (x := x)) tendsto_snd).eventually
      (lt_mem_nhds good)).mono fun _ h _ => h
  · have ts : Tendsto (fun q => q.1.1.2) (l ×ˢ 𝓝 n) (𝓝 0) :=
      (tendsto_snd.comp tendsto_fst).comp tendsto_fst
    have tn := tendsto_snd.add (ts.smul (tendsto_const_nhds (x := x)))
    rw [zero_smul, add_zero] at tn
    have d := disp.comp (tendsto_fst (g := 𝓝 n))
    have diff := ((tends_rad tn).smul d).sub ((tends_rad d).smul tn)
    rw [show rad n = 1 from hn, one_smul] at diff
    exact (diff.eventually_ne (sub_ne_zero.mpr e)).mono fun _ h a =>
      False.elim (h (sub_eq_zero.mpr a))

theorem aperture (pole : V 3) (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ gap in 𝓝 (0 : ℝ), Aperture pole δ ρ gap := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (small_tube pole)]
    with ρ (hρ : 0 < ρ) tube
  filter_upwards [tube, far_uniform pole hδ hρ, (offset pole hρ).curry] with gap safe out ev
  refine ⟨safe, fun a ha θ hθ => out (a, θ) ⟨ha, hθ⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ev]
    with s (hs : 0 < s) test σ hσ B
  let D := s + rad B
  have hD : 0 < D := add_pos_of_pos_of_nonneg hs (rad_nonneg _)
  let k := σ / D
  have unit : |k*s| + rad (k • B) = 1 := by
    rw [abs_mul, rad_smul, ← mul_add, abs_of_pos hs]
    change |σ/D| * D = _
    rw [abs_div, hσ, abs_of_pos hD, div_mul_cancel₀ _ hD.ne']
  obtain ⟨x, hx, hnz, h⟩ := test (k*s, k • B) unit
  refine ⟨x, hx, fun n hn t ht e => ?_⟩
  dsimp only at hnz h
  rw [← smul_smul, ← smul_sub, e, smul_smul] at hnz h
  have hp : 0 ≤ k*t := by
    rw [show k = _ from rfl, div_mul_eq_mul_div]
    exact div_nonneg ht hD.le
  exact ⟨h n hn (aligned_smul hp _), fun et => hnz (by rw [et, mul_zero, zero_smul])⟩

private lemma buffer_le (pole y z : V 3) :
    buffer pole z ≤ buffer pole y + rad (y - z) := by
  rw [buffer, buffer, ← min_add_add_right]
  have tri (c : V 3) : rad (z + c) ≤ rad (y + c) + rad (y - z) := by
    have := rad_sub_rad_le (z + c) (y + c)
    rw [add_sub_add_right_eq_sub, rad_sub_comm] at this
    exact sub_le_iff_le_add'.mp this
  rw [sub_eq_add_neg z, sub_eq_add_neg y pole]
  exact min_le_min (tri _) (tri _)

/-- Near the final length fraction, any angle predicted within `gap`
has actual clearance greater than `gap`. -/
theorem cleared (pole : V 3) (ρ : ℝ) (hg : 0 < gap) :
    ∀ᶠ a in 𝓝 (1 : ℝ), ∀ x, rad x ≤ ρ → ∀ n, rad n = 1 → 0 ≤ score pole gap x n →
      ∀ θ, rad (θ - sky a x n) ≤ gap → gap < buffer pole θ := by
  have unif : ∀ᶠ a in 𝓝 (1 : ℝ), ∀ p ∈ {x | rad x ≤ ρ} ×ˢ {n | rad n = 1},
      rad (sky a p.1 p.2 - sky 1 p.1 p.2) < gap := by
    refine ((isCompact_rad_le ρ).prod (isCompact_rad_eq 1)).eventually_all fun p _ => ?_
    have hp : Tendsto Prod.snd (𝓝 (1 : ℝ) ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd
    have d := tends_rad ((tendsto_sky tendsto_fst hp.fst_nhds hp.snd_nhds).sub
      (tendsto_sky (tendsto_const_nhds (x := 1)) hp.fst_nhds hp.snd_nhds))
    rw [sub_self, rad_zero] at d
    exact d.eventually (gt_mem_nhds hg)
  filter_upwards [unif] with a hu x hx n hn ok θ hθ
  have d : rad (sky a x n - sky 1 x n) < gap := hu (x, n) ⟨hx, hn⟩
  rw [score] at ok
  rarith [d, hθ, ok, buffer_le pole θ (sky a x n), buffer_le pole (sky a x n) (sky 1 x n)]

/-! ## Angular travel integral -/

open MeasureTheory

/-- Region where the profile is used. -/
@[expose] def Span (q : ℝ → ℝ) (b : ℝ) :=
  ∀ t ∈ Icc (-7) b, ContDiffAt ℝ 1 q t ∧ |q t| ≤ 30

/-- Travel speed at squared impact parameter `u`. -/
@[expose] def pace (q : ℝ → ℝ) (u y : ℝ) :=
  (√(1 + 2 * q y * u))⁻¹

@[expose] def duration (q : ℝ → ℝ) (u y : ℝ) :=
  ∫ t in (-7 : ℝ)..y, pace q u t

/-- Angular travel integral; `j` is the angular momentum to frequency ratio.
We use differences to start from a different level. -/
@[expose] def travel (q : ℝ → ℝ) (j : V 3) :=
  duration q (j ⬝ᵥ j)

/-- Impact parameter safely in range. -/
@[expose] def Safe (j : V 3) :=
  j ⬝ᵥ j < 1/100

section

variable {q : ℝ → ℝ} {u y b : ℝ} {j : V 3}

lemma safe_zero : Safe 0 := by rw [Safe, zero_dotProduct]; norm_num

lemma Safe.abs (hj : Safe j) : |j ⬝ᵥ j| < 1/100 := by
  rwa [abs_of_nonneg (show 0 ≤ j ⬝ᵥ j by rw [← rad_sq]; exact sq_nonneg _)]

lemma cont_sq : ContDiff ℝ k (fun j : V 3 => j ⬝ᵥ j) :=
  contDiff_id.dotProduct contDiff_id

lemma isOpen_safe : IsOpen {j | Safe j} :=
  isOpen_lt (cont_sq (k := 1)).continuous continuous_const

lemma Span.sub (h : Span q b) {z : ℝ} (hz : z ≤ b) : Span q z :=
  fun t ht => h t ⟨ht.1, ht.2.trans hz⟩

private lemma radicand {Q : ℝ} (hq : |Q| ≤ 30) (hu : |u| ≤ 1/100) :
    0 < 1 + 2*Q*u := by
  have h : -(30 * (1/100)) ≤ Q*u :=
    (abs_le.mp (by rw [abs_mul]; exact mul_le_mul hq hu (abs_nonneg _) (by norm_num))).1
  rarith [h]

lemma Span.positive (h : Span q b) (hy : y ∈ Icc (-7) b) (hj : Safe j) :
    0 < 1 + 2 * q y * (j ⬝ᵥ j) :=
  radicand (h _ hy).2 hj.abs.le

/-- Pace as function of profile value and squared impact parameter. -/
private def speed (p : ℝ × ℝ) :=
  (√(1 + 2*p.1*p.2))⁻¹

private lemma speed_regular {p : ℝ × ℝ} (hq : |p.1| ≤ 30) (hu : |p.2| ≤ 1/100) :
    ContDiffAt ℝ 1 speed p := by
  have h := radicand hq hu
  exact ((contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_fst).mul contDiffAt_snd)).sqrt
    h.ne').inv (Real.sqrt_pos.mpr h).ne'

private lemma pace_regular (h : Span q b) (hy : y ∈ Icc (-7) b) (hu : |u| ≤ 1/100) :
    ContDiffAt ℝ 1 (Function.uncurry (pace q)) (u, y) :=
  (speed_regular (p := (q y, u)) (h _ hy).2 hu).comp (f := fun z => (q z.2, z.1)) (u, y)
    (((h _ hy).1.comp (u, y) contDiffAt_snd).prodMk contDiffAt_fst)

private lemma duration_regular (h : Span q b) (hy : y ∈ Icc (-7) b) (hu : |u| ≤ 1/100) :
    ContDiffAt ℝ 1 (Function.uncurry (duration q)) (u, y) := by
  refine ContDiffAt.integral (n := 1) (a₀ := fun _ => -7) (r₀ := fun p => pace q p.1.1 p.2)
    contDiffAt_const contDiffAt_snd ?_ (by simp)
  rw [uIcc_of_le hy.1]
  intro t ht
  exact (pace_regular (h.sub hy.2) ht hu).comp (f := fun p => (p.1.1, p.2)) ((u, y), t)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

private lemma pace_cd (h : Span q b) (hy : y ∈ Icc (-7) b) (hu : |u| ≤ 1/100) :
    ContDiffAt ℝ 1 (pace q u) y :=
  (pace_regular h hy hu).comp (f := fun y => (u, y)) y (contDiffAt_const.prodMk contDiffAt_id)

private lemma integrable (h : Span q y) (hy : -7 ≤ y) (hu : |u| ≤ 1/100) :
    IntervalIntegrable (pace q u) volume (-7) y := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hy]
  exact fun _ ht => (pace_cd h ht hu).continuousAt.continuousWithinAt

lemma Span.cd_travel (h : Span q b) (hy : y ∈ Icc (-7) b) (hj : Safe j) :
    ContDiffAt ℝ 1 (Function.uncurry (travel q)) (j, y) :=
  (duration_regular h hy hj.abs.le).comp (f := fun p => (p.1 ⬝ᵥ p.1, p.2)) (j, y)
    (((cont_sq.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)

lemma Span.travel_deriv (h : Span q b) (hy : y ∈ Icc (-7) b) (hj : Safe j) :
    HasDerivAt (travel q j) (pace q (j ⬝ᵥ j) y) y := by
  have c := pace_cd h hy hj.abs.le
  refine intervalIntegral.integral_hasDerivAt_right (integrable (h.sub hy.2) hy.1 hj.abs.le)
    ?_ c.continuousAt
  obtain ⟨_, hs, ho, hv⟩ := mem_nhds_iff.mp (c.eventually (by simp))
  exact ContinuousAt.stronglyMeasurableAtFilter ho
    (fun _ ht => (show ContDiffAt ℝ 1 _ _ from hs ht).continuousAt) _ hv

lemma travel_base (q : ℝ → ℝ) (j : V 3) : travel q j (-7) = 0 :=
  intervalIntegral.integral_same

private lemma duration_zero (q : ℝ → ℝ) (y : ℝ) :
    duration q 0 y = y + 7 := by simp [duration, pace]

lemma travel_zero (q : ℝ → ℝ) (y : ℝ) :
    travel q 0 y = y + 7 := by rw [travel, zero_dotProduct, duration_zero]

end

private lemma speed_lip : ∃ K : NNReal, ∀ (q : ℝ → ℝ) (y : ℝ),
    Span q y → -7 ≤ y → ∀ u v, |u| ≤ 1/100 → |v| ≤ 1/100 →
    |duration q u y - duration q v y| ≤ K * |u-v| * (y+7) := by
  have h : ContDiffOn ℝ 1 speed (Icc (-30) 30 ×ˢ Icc (-(1/100)) (1/100)) :=
    fun _ hp => (speed_regular (abs_le.mpr hp.1) (abs_le.mpr hp.2)).contDiffWithinAt
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith one_ne_zero
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨K, fun q y hp hy u v hu hv => ?_⟩
  rw [duration, duration, ← intervalIntegral.integral_sub (integrable hp hy hu)
    (integrable hp hy hv), ← Real.norm_eq_abs, ← sub_neg_eq_add y 7,
    ← abs_of_nonneg (sub_nonneg.mpr hy)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le hy] at ht
  have m := abs_le.mp (hp _ ⟨ht.1.le, ht.2⟩).2
  have k := hK.dist_le_mul (q t, u) ⟨m, abs_le.mp hu⟩ (q t, v) ⟨m, abs_le.mp hv⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, Real.dist_eq] at k
  exact k

section

variable {ι : Type*} {l : Filter ι}

/-- Convergence to a constant in C¹ via shrinking Lipschitz bounds. -/
private lemma flat_limit {f : ι → ℝ → ℝ} {K : ι → ℝ} {s : ι → Set ℝ}
    {a z : ℝ}
    (hK : Tendsto K l (𝓝 0)) (ha : Tendsto (fun i => f i 0) l (𝓝 a))
    (hs : ∀ᶠ p in l ×ˢ 𝓝 z, 0 ∈ s p.1 ∧ s p.1 ∈ 𝓝 p.2)
    (lip : ∀ᶠ i in l, 0 ≤ K i ∧ ∀ x ∈ s i, ∀ y ∈ s i, |f i x - f i y| ≤ K i * |x-y|)
    (cd : ∀ᶠ p in l ×ˢ 𝓝 z, ContDiffAt ℝ 1 (f p.1) p.2) :
    TendsCAt 1 l f (fun _ => a) z := by
  have limK : Tendsto (fun p => K p.1) (l ×ˢ 𝓝 z) (𝓝 0) := hK.comp tendsto_fst
  apply TendsCAt.succ (N := 0)
  · have hz : Tendsto (fun p => f p.1 p.2 - f p.1 0) (l ×ˢ 𝓝 z) (𝓝 0) := by
      have h := limK.mul tendsto_snd.abs
      rw [zero_mul] at h
      refine squeeze_zero_norm' ?_ h
      filter_upwards [tendsto_fst.eventually lip, hs] with p hl hs
      simpa only [Real.norm_eq_abs, sub_zero] using hl.2 p.2 (mem_of_mem_nhds hs.2) 0 hs.1
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hz.add (ha.comp tendsto_fst)
  · exact cd.mono fun _ h => h.differentiableAt_one
  · exact .of_forall fun _ => differentiableAt_const _
  · rw [fderiv_fun_const]
    apply TendsCAt.zero
    · refine squeeze_zero_norm' ?_ limK
      filter_upwards [tendsto_fst.eventually lip, hs, cd] with p hl hs hc
      exact hc.differentiableAt_one.hasFDerivAt.le_of_lipschitzOn hs.2 (C := ⟨_, hl.1⟩)
        (LipschitzOnWith.of_dist_le_mul fun _ hx _ hy => hl.2 _ hx _ hy)
    · exact cd.mono fun _ h => h.continuousAt_fderiv one_ne_zero
    · exact .of_forall fun _ => continuousAt_const

/-- Rescaled travel integral on impact parameters of order s, as s tends to
zero. Only a Lipschitz estimate is required; no uniform profile smoothness. -/
private lemma duration_limit {q : ι → ℝ → ℝ} {s y : ι → ℝ} {a : ℝ}
    (hs : Tendsto s l (𝓝 0)) (hl : Tendsto (fun i => s i * y i) l (𝓝 a))
    (hq : ∀ᶠ i in l, 0 < s i ∧ -7 ≤ y i ∧ Span (q i) (y i)) (z : ℝ) :
    TendsCAt 1 l (fun i u => s i * duration (q i) (s i ^ 2 * u) (y i)) (fun _ => a) z := by
  obtain ⟨K, hK⟩ := speed_lip
  have hy : Tendsto (fun i => s i * (y i + 7)) l (𝓝 a) := by
    simpa only [mul_add, zero_mul, add_zero] using hl.add (hs.mul_const 7)
  let S i := {u : ℝ | |s i ^ 2 * u| < 1/100}
  have ev : ∀ᶠ p in l ×ˢ 𝓝 z, p.2 ∈ S p.1 := by
    have t := (((hs.comp tendsto_fst).pow 2).mul (tendsto_snd (g := 𝓝 z))).abs
    exact t.eventually (gt_mem_nhds (by norm_num))
  apply flat_limit (s := S) (K := fun i => s i * (y i + 7) * K * s i ^ 2)
  · simpa using (hy.mul_const (K : ℝ)).mul (hs.pow 2)
  · simpa only [mul_zero, duration_zero] using hy
  · filter_upwards [ev] with p hp
    have op : IsOpen (S p.1) := isOpen_lt (continuous_const.mul continuous_id).abs continuous_const
    exact ⟨show |s p.1 ^ 2 * 0| < 1/100 by norm_num, op.mem_nhds hp⟩
  · filter_upwards [hq] with i ⟨pos, b, span⟩
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg pos.le (by rarith [b])) K.coe_nonneg)
      (sq_nonneg _), fun u hu v hv => ?_⟩
    have d := hK _ _ span b (s i ^ 2 * u) (s i ^ 2 * v) (le_of_lt hu) (le_of_lt hv)
    rw [← mul_sub, abs_mul, abs_of_pos pos]
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (s i))] at d
    rarith [mul_le_mul_of_nonneg_left d pos.le]
  · filter_upwards [ev, tendsto_fst.eventually hq] with p hp h
    have c : ContDiffAt ℝ 1 (fun u => (s p.1 ^ 2 * u, y p.1)) p.2 :=
      (contDiffAt_const.mul contDiffAt_id).prodMk contDiffAt_const
    exact contDiffAt_const.mul ((duration_regular h.2.2 ⟨h.2.1, le_rfl⟩ (le_of_lt hp)).comp
      (f := fun u => (s p.1 ^ 2 * u, y p.1)) p.2 c)

end

/-! ## Flat head and angle formula -/

/-- Impact vector for flat-head launch from `x`, here the position in
Minkowski similarity units. -/
@[expose] def impact (x n : V 3) : V 3 :=
  (1 + x ⬝ᵥ n)⁻¹ • (x ⨯₃ n)

private def coeff (x n : V 3) := 1 + 2 * (x ⬝ᵥ n) + x ⬝ᵥ x

/-- Exit displacement coefficient. Solve `rad (x + t • (n + x)) = 1/6` with
the indicated time sign, using unit length of n. Formula extends off
sphere. -/
private def lag (σ : ℝ) (x n : V 3) :=
  let a := coeff x n
  let b := x ⬝ᵥ (n + x)
  (σ * √(b^2 + a * (1/36 - x ⬝ᵥ x)) - b) / a

/-- Signed angle at exit through y = −7. -/
def initial (σ : ℝ) (x n : V 3) : V 3 :=
  (σ * 6) • (x + lag σ x n • (n + x))

/-- Signed angle further out. -/
@[expose] def arc (q : ℝ → ℝ) (σ y : ℝ) (x n : V 3) : V 3 :=
  let j := impact x n
  spin ((σ * travel q j y) • j) (initial σ x n)

section

variable {x n : V 3} {σ : ℝ}

private lemma cross_bound (x n : V 3) : rad (x ⨯₃ n) ≤ rad x * rad n := by
  apply le_of_sq_le_sq _ (mul_nonneg (rad_nonneg _) (rad_nonneg _))
  rw [rad_sq, cross_dot_cross, mul_pow, rad_sq, rad_sq]
  rw [dotProduct_comm n x]
  exact sub_le_self _ (mul_self_nonneg _)

private lemma lower (hx : rad x < 1/100) (hn : rad n ≤ 1) : - (1/100) < x ⬝ᵥ n :=
  (abs_lt.mp ((abs_dotProduct_le x n).trans_lt
    ((mul_le_of_le_one_right (rad_nonneg x) hn).trans_lt hx))).1

lemma impact_pos (hx : rad x < 1/100) (hn : rad n ≤ 1) :
    0 < 1 + x ⬝ᵥ n := by rarith [lower hx hn]

lemma impact_safe (hx : rad x < 1/100) (hn : rad n ≤ 1) :
    Safe (impact x n) := by
  have c : rad (impact x n) < 1/10 := by
    rw [impact, rad_smul, abs_inv, abs_of_pos (impact_pos hx hn),
      inv_mul_lt_iff₀ (impact_pos hx hn)]
    rarith [cross_bound x n, mul_le_of_le_one_right (rad_nonneg x) hn, hx, lower hx hn]
  rw [Safe, ← rad_sq]
  calc
    _ < (1/10 : ℝ)^2 := pow_lt_pow_left₀ c (rad_nonneg _) (by decide)
    _ = _ := by norm_num

lemma impact_cd (hx : rad x < 1/100) (hn : rad n ≤ 1) :
    ContDiffAt ℝ k (Function.uncurry impact) (x, n) :=
  ((contDiffAt_const.add (contDiffAt_fst.dotProduct contDiffAt_snd)).inv
    (impact_pos hx hn).ne').smul contDiff_cross.contDiffAt

private lemma inside (hx : rad x < 1/100) : 0 < 1/36 - x ⬝ᵥ x := by
  rw [← rad_sq]
  rarith [pow_lt_pow_left₀ hx (rad_nonneg _) (by decide : (2:ℕ) ≠ 0)]

private lemma coeff_pos (hx : rad x < 1/100) (hn : rad n ≤ 1) : 0 < coeff x n := by
  rw [coeff, ← rad_sq]
  rarith [lower hx hn, sq_nonneg (rad x)]

private lemma root {a b c t : ℝ} (ha : 0 < a) (hc : 0 < c) (hσ : |σ| = 1)
    (ht : 0 ≤ σ*t) (hg : a*t^2 + 2*b*t = c) :
    (σ * √(b^2+a*c) - b)/a = t := by
  have ht' : 0 < σ*t := by
    rcases eq_or_lt_of_le ht with e|p
    · rcases mul_eq_zero.mp e.symm with rfl|rfl
      · simp at hσ
      · rarith [hc, hg]
    · exact p
  have hs : σ^2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have pos : 0 < σ*(a*t + b) := by
    rw [← mul_lt_mul_iff_right₀ ht']
    rarith [hs * (t*(a*t+b)), mul_nonneg ha.le (sq_nonneg t), hc, hg]
  have he : b^2+a*c = (σ*(a*t+b))^2 := by
    rw [mul_pow, hs, ← hg]
    rarith
  rw [he, Real.sqrt_sq pos.le, div_eq_iff ha.ne']
  rarith [hs * (a*t+b)]

lemma initial_eq {t : ℝ} (hx : rad x < 1/100) (hn : rad n = 1)
    (hσ : |σ| = 1) (ht : 0 ≤ σ*t)
    (he : rad (x + t • (n + x)) = 1/6) :
    initial σ x n = (σ*6) • (x + t • (n + x)) := by
  have hs := rad_sq (x + t • (n + x))
  rw [he] at hs
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    rad_eq_one.mp hn, smul_eq_mul] at hs
  rw [dotProduct_comm n x] at hs
  have e : lag σ x n = t := by
    apply root (coeff_pos hx hn.le) (inside hx) hσ ht
    rw [coeff, dotProduct_add]
    rarith [hs]
  rw [initial, e]

private lemma cd_initial (hx : rad x < 1/100) (ha : 0 < coeff x n) (σ : ℝ) :
    ContDiffAt ℝ k (Function.uncurry (initial σ)) (x, n) := by
  have X : ContDiffAt ℝ k Prod.fst (x, n) := contDiffAt_fst
  have N := (contDiffAt_snd.add X)
  have B := X.dotProduct N
  have XX := X.dotProduct X
  have A : ContDiffAt ℝ k (Function.uncurry coeff) (x, n) :=
    (contDiffAt_const.add (contDiffAt_const.mul (X.dotProduct contDiffAt_snd))).add XX
  have D : ContDiffAt ℝ k (Function.uncurry (lag σ)) (x, n) :=
    ((contDiffAt_const.mul (((B.pow 2).add (A.mul (contDiffAt_const.sub XX))).sqrt
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha (inside hx))).ne')).sub B).div A ha.ne'
  exact (contDiffAt_const (c := σ*6)).smul (X.add (D.smul N))

private lemma initial_zero (hσ : |σ| = 1) (n : V 3) : initial σ 0 n = n := by
  have e : (σ*6) * lag σ 0 n = 1 := by
    simp only [lag, coeff, zero_dotProduct, add_zero, mul_zero, sub_zero, one_mul, div_one,
      zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]
    have hs : σ^2 = 1 := by rw [← sq_abs, hσ, one_pow]
    rw [show √((1:ℝ)/36) = 1/6 by
      rw [show (1:ℝ)/36 = (1/6)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rarith [hs]
  rw [initial, zero_add, add_zero, smul_smul, e, one_smul]

lemma Span.cd_arc {q : ℝ → ℝ} {y b : ℝ} (h : Span q b)
    (hy : y ∈ Icc (-7) b) (hx : rad x < 1/100) (hn : rad n ≤ 1) (σ : ℝ) :
    ContDiffAt ℝ 1 (fun p : ℝ × V 3 × V 3 => arc q σ p.1 p.2.1 p.2.2) (y, x, n) := by
  have I := (impact_cd (k := 1) hx hn).comp (f := Prod.snd) (y, x, n) contDiffAt_snd
  have L := (cd_initial (k := 1) hx (coeff_pos hx hn) σ).comp
    (f := Prod.snd) (y, x, n) contDiffAt_snd
  have T := (h.cd_travel hy (impact_safe hx hn)).comp (y, x, n) (I.prodMk contDiffAt_fst)
  have R := (((contDiffAt_const (c := σ)).mul T).smul I).prodMk L
  exact contDiff_spin.contDiffAt.comp (y, x, n) R

end

private def turnRate (p : ℝ × V 3 × V 3) :=
  (1 + (p.1 • p.2.1) ⬝ᵥ p.2.2)⁻¹ • (p.2.1 ⨯₃ p.2.2)

private lemma turnRate_zero (p : V 3 × V 3) : turnRate (0, p) = p.1 ⨯₃ p.2 := by
  dsimp [turnRate]
  rw [zero_smul, zero_dotProduct, add_zero, inv_one, one_smul]

private lemma cdRate (p : V 3 × V 3) : ContDiffAt ℝ 1 turnRate (0, p) :=
  ((contDiffAt_const.add ((contDiffAt_fst.smul contDiffAt_snd.fst).dotProduct
    contDiffAt_snd.snd)).inv (by simp)).smul (contDiff_cross.comp contDiff_snd).contDiffAt

private lemma scaled (q : ℝ → ℝ) (σ y s : ℝ) (x n : V 3) :
    arc q σ y (s • x) n =
      let j := turnRate (s, x, n)
      spin ((σ * (s * duration q (s^2 * (j ⬝ᵥ j)) y)) • j)
        (initial σ (s • x) n) := by
  have e : impact (s • x) n = s • turnRate (s, x, n) := by
    rw [impact, turnRate, smul_cross, smul_comm]
  unfold arc
  rw [e]
  dsimp only [travel]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc s s, ← sq, smul_smul, mul_assoc, mul_comm _ s]

/-- C¹ limit of the scaled angle map. The scale s could be the reciprocal
full length or, to detect crossing rank, reciprocal distance to I horizon. -/
lemma arc_limit {ι : Type*} {l : Filter ι}
    {q : ι → ℝ → ℝ} {s y : ι → ℝ} {a σ : ℝ}
    (hs : Tendsto s l (𝓝 0)) (hl : Tendsto (fun i => s i * y i) l (𝓝 a))
    (hq : ∀ᶠ i in l, 0 < s i ∧ -7 ≤ y i ∧ Span (q i) (y i))
    (hσ : |σ| = 1)
    (p : V 3 × V 3) :
    TendsCAt 1 l (fun i z => arc (q i) σ (y i) (s i • z.1) z.2)
      (Function.uncurry (sky (σ*a))) p := by
  have S := tendsCAt_const (n := 1) (x := p) hs
  have R := (S.prodMk tendsCAt_id).andThen (cdRate p).tendsCAt
  have U := R.andThen cont_sq.contDiffAt.tendsCAt
  have D := U.andThen (duration_limit hs hl hq _)
  have A := (((tendsCAt_const (tendsto_const_nhds (x := σ))).mul D).smul R)
  have B := ((S.smul tendsCAt_fst).prodMk tendsCAt_snd).andThen
    (cd_initial (x := (0:ℝ) • p.1) (n := p.2) (by norm_num) (by simp [coeff]) σ).tendsCAt
  have T := (A.prodMk B).andThen contDiff_spin.contDiffAt.tendsCAt
  refine T.congr (.of_forall fun z => (scaled ..).symm) (.of_forall fun z => ?_)
  dsimp only [Function.uncurry, sky]
  rw [zero_smul, initial_zero hσ, turnRate_zero]

end

/-! ## Uniform consequences

Near center at any level, the angle map in the launch direction is
close to identity (ambiently, hence also as to injectivity). At level c
we also vary the launch position; the pair of maps for forward and backward
crossing detects all contact-plane variations. This uses scaling by c rather
than Y — we don't need a lower bound on c/Y.
-/

/-- Accuracy properties of a signed angle map. -/
structure Clear (f : V 3 → V 3) : Prop where
  inj : ∀ ⦃n n'⦄, rad n = 1 → rad n' = 1 → f n = f n' → n = n'
  slope : ∀ ⦃n⦄, rad n = 1 → Function.Injective (fderiv ℝ f n)
  close : ∀ ⦃n⦄, rad n = 1 → rad (f n - n) < 0.000001
  aim : ∀ ⦃p⦄, rad p = 1 → ‖fderiv ℝ (fun z => f (-dir z) + dir z) p‖ < 0.0001

/-- Contact variations which don't change either crossing angle
to first order must vanish. -/
@[expose] def Duplex (q : ℝ → ℝ) (Y c : ℝ) (x : V 3) : Prop :=
  ∀ ⦃X N : ℝ → V 3⦄ ⦃t : ℝ⦄ ⦃v w : V 3⦄,
    X t = x → rad (N t) = 1 →
    HasDerivAt X v t → HasDerivAt N w t → N t ⬝ᵥ v = 0 →
    HasDerivAt (fun t => arc q 1 c (Y⁻¹ • X t) (N t)) 0 t →
    HasDerivAt (fun t => arc q (-1) c (Y⁻¹ • X t) (N t)) 0 t →
    v = 0 ∧ w = 0

structure Fine (ρ gap : ℝ) (q : ℝ → ℝ) (Y c : ℝ) : Prop where
  clear : ∀ ⦃x : V 3⦄, rad x ≤ ρ → ∀ ⦃y⦄, y ∈ Icc (-7) Y → ∀ ⦃σ⦄, |σ| = 1 →
    Clear (arc q σ y (Y⁻¹ • x))
  predict : ∀ ⦃x : V 3⦄, rad x ≤ ρ → ∀ ⦃y⦄, y ∈ Icc (-7) Y → ∀ ⦃σ⦄, |σ| = 1 →
    ∀ ⦃n⦄, rad n = 1 →
      rad (arc q σ y (Y⁻¹ • x) n - sky (σ * (Y⁻¹ * y)) x n) ≤ gap
  duplex : ∀ ⦃x : V 3⦄, rad x ≤ ρ → Duplex q Y c x

section
variable {ι : Type} {l : Filter ι}

private lemma injectivity {f : ι → V 3 → V 3}
    (h : ∀ n, TendsCAt 1 l f id n) :
    ∀ᶠ i in l, ∀ n n', rad n = 1 → rad n' = 1 → f i n = f i n' → n = n' := by
  let g i z := f i z - z
  have lim (n) : TendsCAt 1 l g (fun _ => 0) n :=
    ((h n).sub tendsCAt_id).congr (.of_forall fun _ => rfl) (.of_forall fun _ => sub_self _)
  let K : Set (V 3) := Metric.closedBall 0 1
  have mem {n : V 3} (hn : rad n = 1) : n ∈ K :=
    mem_closedBall_zero_iff.mpr ((norm_le_rad n).trans_eq hn)
  have ev : ∀ᶠ i in l, ∀ n ∈ K, ContDiffAt ℝ 1 (g i) n ∧ ‖fderiv ℝ (g i) n‖ < 1/2 := by
    refine (isCompact_closedBall _ _).eventually_all fun n _ => ?_
    have d := ((lim n).fderiv_right (m := 0) le_rfl).tendsto.norm
    rw [fderiv_fun_const, Pi.zero_apply, norm_zero] at d
    exact ((lim n).eventually_contDiffAt le_rfl (by decide)).and (d.eventually
      (gt_mem_nhds (by norm_num)))
  filter_upwards [ev] with i hi n n' hn hn' he
  have b := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun n hn => (hi n hn).1.differentiableAt_one) (fun n hn => (hi n hn).2.le)
    (mem hn') (mem hn)
  dsimp only [g] at b
  rw [he, sub_sub_sub_cancel_left, norm_sub_rev n' n] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by rarith [b]))

private lemma clear_limit {f : ι → V 3 → V 3}
    (h : ∀ n, TendsCAt 1 l f id n) : ∀ᶠ i in l, Clear (f i) := by
  have ev : ∀ᶠ i in l, ∀ n ∈ {n | rad n = 1},
      Function.Injective (fderiv ℝ (f i) n) ∧ rad (f i n - n) < 0.000001 ∧
      ‖fderiv ℝ (fun z => f i (-dir z) + dir z) n‖ < 0.0001 := by
    refine (isCompact_rad_eq 1).eventually_all fun n (hn : rad n = 1) => ?_
    have val := (continuous_rad.tendsto (n - n)).comp ((h n).tendsto.sub tendsto_snd)
    rw [sub_self, rad_zero] at val
    have d := ((h n).fderiv_right (m := 0) le_rfl).tendsto
    rw [fderiv_id] at d
    refine (d.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
      (fun _ _ h => h))).and ((val.eventually (gt_mem_nhds (by norm_num))).and ?_)
    have ddir : TendsCAt 1 l (fun _ => dir) dir n :=
      (contDiffAt_dir (rad_pos_iff.mp (hn.symm ▸ zero_lt_one))).tendsCAt
    have lim : TendsCAt 1 l (fun i z => f i (-dir z) + dir z) (fun _ => 0) n :=
      ((ddir.neg.andThen (h _)).add ddir).congr (.of_forall fun _ => rfl)
        (.of_forall fun _ => neg_add_cancel _)
    have d' := (lim.fderiv_right (m := 0) le_rfl).tendsto.norm
    rw [fderiv_fun_const, Pi.zero_apply, norm_zero] at d'
    exact d'.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [injectivity h, ev] with i inj hi
  exact ⟨fun _ _ => inj _ _, fun _ hn => (hi _ hn).1,
    fun _ hn => (hi _ hn).2.1, fun _ hn => (hi _ hn).2.2⟩

private abbrev SkyPair := V 3 × V 3

private def rank (n : V 3) (A B : SkyPair →L[ℝ] V 3) :=
  ∀ v, n ⬝ᵥ v.1 = 0 → A v = 0 → B v = 0 → v = 0

private lemma stable {n : ι → V 3} {A B : ι → SkyPair →L[ℝ] V 3}
    {n₀ : V 3} {A₀ B₀ : SkyPair →L[ℝ] V 3}
    (hn : Tendsto n l (𝓝 n₀)) (ha : Tendsto A l (𝓝 A₀)) (hb : Tendsto B l (𝓝 B₀))
    (hr : rank n₀ A₀ B₀) :
    ∀ᶠ i in l, rank (n i) (A i) (B i) := by
  have ev : ∀ᶠ i in l, ∀ v ∈ Metric.sphere 0 1,
      (n i ⬝ᵥ v.1, A i v, B i v) ≠ (0, 0, 0) := by
    refine (isCompact_sphere _ _).eventually_all fun v hv => ?_
    have t : Tendsto Prod.snd (l ×ˢ 𝓝 v) (𝓝 v) := tendsto_snd
    have e : Continuous (fun p : (SkyPair →L[ℝ] V 3) × SkyPair => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have a := (e.tendsto _).comp ((ha.comp tendsto_fst).prodMk_nhds t)
    have b := (e.tendsto _).comp ((hb.comp tendsto_fst).prodMk_nhds t)
    apply (((hn.comp tendsto_fst).dotProduct t.fst_nhds).prodMk_nhds
      (a.prodMk_nhds b)).eventually_ne
    rintro e
    simp only [Prod.mk.injEq] at e
    rw [hr v e.1 e.2.1 e.2.2, Metric.mem_sphere, dist_self] at hv
    exact zero_ne_one hv
  filter_upwards [ev] with i hi v hn ha hb
  by_contra hv
  have unit : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  apply hi _ unit
  rw [Prod.smul_fst, dotProduct_smul, hn, map_smul, map_smul, ha, hb]
  simp

private lemma rank_sky {n : V 3} (hn : rad n = 1) :
    rank n (fderiv ℝ (Function.uncurry (sky 1)) (0, n))
      (fderiv ℝ (Function.uncurry (sky (-1))) (0, n)) := by
  rintro ⟨v, w⟩ (h : n ⬝ᵥ v = 0) ha hb
  have eq : v ⨯₃ n ⨯₃ n = -v := by
    rw [cross_cross_eq_smul_sub_smul, dotProduct_comm v n, h, rad_eq_one.mp hn, one_smul,
      zero_smul, zero_sub]
  rw [fderiv_sky, eq, one_smul, neg_add_eq_zero] at ha
  rw [fderiv_sky, eq, neg_one_smul, neg_neg, ← ha, ← two_smul ℝ, smul_eq_zero] at hb
  rw [← ha, hb.resolve_left (by norm_num)]
  rfl

/-- Path formulation of rank. -/
private def separation (A B : SkyPair → V 3) (x : V 3) :=
  ∀ ⦃f : ℝ → SkyPair⦄ ⦃t⦄ ⦃v⦄,
    (f t).1 = x → rad (f t).2 = 1 →
    HasDerivAt f v t → (f t).2 ⬝ᵥ v.1 = 0 →
    HasDerivAt (A ∘ f) 0 t → HasDerivAt (B ∘ f) 0 t → v = 0

private lemma separation_limit {x : ι → V 3} {A B : ι → SkyPair → V 3}
    (hx : Tendsto x l (𝓝 0))
    (ha : ∀ z, TendsCAt 1 l A (Function.uncurry (sky 1)) z)
    (hb : ∀ z, TendsCAt 1 l B (Function.uncurry (sky (-1))) z) :
    ∀ᶠ i in l, separation (A i) (B i) (x i) := by
  have ev : ∀ᶠ i in l, ∀ n ∈ {n : V 3 | rad n = 1},
      ContDiffAt ℝ 1 (A i) (x i, n) ∧ ContDiffAt ℝ 1 (B i) (x i, n) ∧
      rank n (fderiv ℝ (A i) (x i, n)) (fderiv ℝ (B i) (x i, n)) := by
    refine (isCompact_rad_eq 1).eventually_all fun n hn => ?_
    have t : Tendsto (fun p => (p.1, x p.1, p.2)) (l ×ˢ 𝓝 n) (l ×ˢ 𝓝 (0, n)) :=
      tendsto_fst.prodMk ((hx.comp tendsto_fst).prodMk_nhds tendsto_snd)
    have a := t.eventually ((ha _).eventually_contDiffAt le_rfl (by decide))
    have b := t.eventually ((hb _).eventually_contDiffAt le_rfl (by decide))
    exact a.and (b.and (stable tendsto_snd
      ((((ha _).fderiv_right (m := 0) le_rfl).tendsto).comp t)
      ((((hb _).fderiv_right (m := 0) le_rfl).tendsto).comp t)
      (rank_sky hn)))
  filter_upwards [ev] with i hi f t v he hn d h da db
  have hi' := hi _ hn
  rw [← he, Prod.mk.eta] at hi'
  obtain ⟨a, b, r⟩ := hi'
  exact r _ h (a.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t d |>.unique da)
    (b.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t d |>.unique db)

private def shoot (q : ℝ → ℝ) (c σ y : ℝ) (z : SkyPair) :=
  arc q σ y (c⁻¹ • z.1) z.2

private lemma duplex_of {q : ℝ → ℝ} {Y c : ℝ} {x : V 3} (hc : c ≠ 0) (hY : Y ≠ 0)
    (h : separation (shoot q c 1 c) (shoot q c (-1) c) ((c/Y) • x)) :
    Duplex q Y c x := by
  rintro X N t v w rfl hn dx dn contact da db
  have d := (dx.const_smul (c/Y)).prodMk dn
  have zero : ((c/Y) • v, w) = (0, 0) := by
    refine h rfl hn d ?_ ?_ ?_
    · dsimp only
      rw [dotProduct_smul, contact, smul_zero]
    all_goals
      simp only [Function.comp_def, shoot, Pi.smul_apply, smul_smul, div_eq_mul_inv,
        inv_mul_cancel_left₀ hc]
    · exact da
    · exact db
  rw [Prod.mk.injEq, smul_eq_zero, or_iff_right (div_ne_zero hc hY)] at zero
  exact zero

end

/-! We uniformize in the level by compactness of its rescaled version. -/

private structure Level where
  Y : ℝ
  x : V 3
  y : ℝ
  q : ℝ → ℝ
  valid : y ∈ Icc (-7) Y
  span : Span q y

namespace Level

private def frac (z : Level) := z.Y⁻¹ * z.y

private def point (z : Level) := ((z.Y, z.x), z.frac)

private def near (x : V 3) (a : ℝ) : Filter Level :=
  comap point ((atTop ×ˢ 𝓝 x) ×ˢ 𝓝 a)

variable {u : V 3} {a : ℝ}

private lemma tends : Tendsto point (near u a) ((atTop ×ˢ 𝓝 u) ×ˢ 𝓝 a) :=
  tendsto_comap

private lemma large : Tendsto Y (near u a) atTop :=
  tendsto_fst.comp (tendsto_fst.comp tends)

private lemma tends_x : Tendsto x (near u a) (𝓝 u) :=
  tendsto_snd.comp (tendsto_fst.comp tends)

private lemma tends_frac : Tendsto frac (near u a) (𝓝 a) :=
  tendsto_snd.comp tends

private lemma uniform {P : Level → Prop} (h : ∀ a, ∀ᶠ z in near u a, P z) :
    ∀ᶠ p in atTop ×ˢ 𝓝 u,
      ∀ y q (hy : y ∈ Icc (-7) p.1) (hq : Span q y), P ⟨p.1, p.2, y, q, hy, hq⟩ := by
  have ev : ∀ᶠ p in atTop ×ˢ 𝓝 u, ∀ a ∈ Icc (-1) 1, ∀ ⦃z : Level⦄,
      z.point = (p, a) → P z :=
    isCompact_Icc.eventually_all fun a _ => mem_comap'.mp (h a)
  filter_upwards [ev, tendsto_fst.eventually (eventually_gt_atTop 7)]
    with p hp hlarge y q hy hq
  refine hp (p.1⁻¹ * y) ?_ rfl
  have pos : 0 < p.1 := lt_trans (by norm_num) hlarge
  exact ⟨(le_inv_mul_iff₀ pos).mpr (by rarith [hlarge, hy.1]),
    (inv_mul_le_iff₀ pos).mpr (by simpa using hy.2)⟩

private def law (z : Level) (σ : ℝ) :=
  shoot z.q z.Y σ z.y

private def ray (z : Level) (σ : ℝ) (n : V 3) :=
  law z σ (z.x, n)

private lemma limit {σ : ℝ} (hσ : |σ| = 1) (z) :
    TendsCAt 1 (near u a) (fun z => law z σ)
      (Function.uncurry (sky (σ*a))) z := by
  refine arc_limit (tendsto_inv_atTop_zero.comp large) tends_frac ?_ hσ z
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with z hz
  exact ⟨inv_pos.mpr hz, z.valid.1, z.span⟩

private lemma limit_ray {σ : ℝ} (hσ : |σ| = 1) (n) :
    TendsCAt 1 (near u a) (fun z => ray z σ) (sky (σ*a) u) n :=
  ((tendsCAt_const tends_x).prodMk tendsCAt_id).andThen (limit hσ _)

private lemma ev_sign {P : Level → ℝ → Prop} (h : ∀ σ, |σ| = 1 → ∀ᶠ z in near u a, P z σ) :
    ∀ᶠ z in near u a, ∀ σ, |σ| = 1 → P z σ := by
  filter_upwards [h 1 abs_one, h (-1) (by simp)] with z h₁ h₂ σ hσ
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · exact h₁
  · exact h₂

private def accuracy (z : Level) :=
  (∀ σ, |σ| = 1 → Clear (z.ray σ)) ∧
    (z.y = z.Y → separation (z.law 1) (z.law (-1)) z.x)

private lemma accurate : ∀ᶠ z in near 0 a, z.accuracy := by
  unfold accuracy
  rw [eventually_and]
  constructor
  · refine ev_sign (fun σ hσ => clear_limit fun n => ?_)
    have e : id = sky (σ*a) 0 := (funext (sky_origin _)).symm
    rw [e]
    exact limit_ray hσ n
  · by_cases ha : a = 1
    · subst a
      have e (σ) (hσ : |σ| = 1) :=
        limit (u := 0) (a := 1) hσ
      simp only [mul_one] at e
      exact (separation_limit tends_x (e 1 abs_one) (e (-1) (by simp))).mono fun _ h _ => h
    · filter_upwards [large.eventually (eventually_gt_atTop 0),
        tends_frac.eventually_ne ha] with z hz ne he
      exact (ne (by rw [frac, he, inv_mul_cancel₀ hz.ne'])).elim

private def prediction (gap : ℝ) (z : Level) :=
  ∀ σ, |σ| = 1 → ∀ n, rad n = 1 →
    rad (z.ray σ n - sky (σ * z.frac) z.x n) ≤ gap

private lemma predicted {gap : ℝ} (hgap : 0 < gap) : ∀ᶠ z in near u a, prediction gap z := by
  refine ev_sign fun σ hσ => ?_
  refine (isCompact_rad_eq 1).eventually_all (X := V 3) fun n _ => ?_
  have t := (limit_ray (u := u) (a := a) hσ n).tendsto
  have d := t.sub (tendsto_sky
    ((tendsto_const_nhds (x := σ)).mul (tends_frac.comp tendsto_fst))
    (tends_x.comp tendsto_fst) tendsto_snd)
  rw [sub_self] at d
  have r := (continuous_rad.tendsto 0).comp d
  rw [rad_zero] at r
  exact r.eventually (ge_mem_nhds hgap)

end Level

open Level in
theorem fine :
    ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ gap > 0, ∀ᶠ c in atTop, ∀ Y ≥ c,
      ∀ q, Span q Y → Fine ρ gap q Y c := by
  -- First the fixed tube.
  obtain ⟨S, hS, U, hU, h⟩ := mem_prod_iff.mp (uniform (fun _ => accurate))
  obtain ⟨C, hC⟩ := mem_atTop_sets.mp hS
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [gt_mem_nhds hr] with ρ hρ gap hgap
  have hu (x) (hx : rad x ≤ ρ) : x ∈ U :=
    sub (mem_ball_zero_iff.mpr ((norm_le_rad _).trans_lt (hx.trans_lt hρ)))
  -- We can ensure the finer angular prediction throughout the fixed tube.
  have ev : ∀ᶠ Y in atTop, ∀ x ∈ {x : V 3 | rad x ≤ ρ},
      ∀ y q (hy : y ∈ Icc (-7) Y) (hq : Span q y), prediction gap ⟨Y, x, y, q, hy, hq⟩ :=
    (isCompact_rad_le ρ).eventually_all fun _ _ => uniform (fun _ => predicted hgap)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ev
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop M, eventually_gt_atTop 0]
    with c hc hm hp Y hY q hq
  constructor
  · intro x hx y hy σ hσ
    exact (@h (Y, x) ⟨hC Y (hc.trans hY), hu x hx⟩ y q hy (hq.sub hy.2)).1 σ hσ
  · intro x hx y hy σ hσ n hn
    exact hM Y (hm.trans hY) x hx y q hy (hq.sub hy.2) σ hσ n hn
  · intro x hx
    have pos := hp.trans_le hY
    have hr' : rad ((c/Y) • x) ≤ ρ := by
      rw [rad_smul, abs_of_pos (div_pos hp pos)]
      exact le_trans (mul_le_of_le_one_left (rad_nonneg _) ((div_le_one pos).mpr hY)) hx
    exact duplex_of hp.ne' pos.ne' ((@h (c, (c/Y) • x) ⟨hC c hc, hu _ hr'⟩ c q
      ⟨by change -7 ≤ c; rarith [hp], le_rfl⟩ (hq.sub hY)).2 rfl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact
