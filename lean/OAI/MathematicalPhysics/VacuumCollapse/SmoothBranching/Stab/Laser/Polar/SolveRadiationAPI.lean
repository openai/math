module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Trig

/-!
# Helmholtz kernel and radiation — interface

Particular solution for a rapidly decreasing source, pure outgoing with *smooth*
coefficient in inverse radius. Entire homogeneous solutions: from a two-wave
asymptotic (even modulo L²), recover antipodal relation and Herglotz representation;
conversely a smooth plane-wave density gives such an asymptotic with second-order
error. The signs are for time factor `exp(ikT)`.

For Hl4; cf. V K3.3 (also K5).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ContDiff FastInstances
local notation "π" => Real.pi

def lap3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : V 3 → E) (x : V 3) : E :=
  ∑ i, pd i (pd i u) x

def helm (k : ℤ) (u : V 3 → ℂ) (x : V 3) : ℂ :=
  lap3 u x + k ^ 2 * u x

def planeWave (k : ℤ) (p : V 3 → ℂ) (x : V 3) : ℂ :=
  ∫ d, oscK (-k) (d ⬝ᵥ x) * p d ∂(roundArea 3)

def radWave (k : ℤ) (a b : V 3 → ℂ) (x : V 3) : ℂ :=
  (oscK k (rad x) * a (dir x) + oscK (-k) (rad x) * b (dir x)) / rad x

class Radiation : Prop where
  repr {k : ℤ} (hk : k ≠ 0) {u a b e : V 3 → ℂ} (hu : ContDiff ℝ ∞ u)
    (hh : ∀ x, helm k u x = 0)
    (ha : ContinuousOn a {d | rad d = 1}) (hb : ContinuousOn b {d | rad d = 1})
    (he : MemLp e 2 volume)
    (hr : (fun x ↦ u x - radWave k a b x - e x) =o[cocompact _] (fun x ↦ (rad x)⁻¹)) :
    (∀ d, rad d = 1 → b d = -a (-d)) ∧
    ∀ x, u x = planeWave k (fun d ↦ ((k : ℂ) * Complex.I / (2 * π)) * a (-d)) x
  outgoing_zero {k : ℤ} (hk : k ≠ 0) {u b e : V 3 → ℂ} (hu : ContDiff ℝ ∞ u)
    (hh : ∀ x, helm k u x = 0)
    (hb : ContinuousOn b {d | rad d = 1})
    (he : MemLp e 2 volume)
    (hr : (fun x ↦ u x - oscK (-k) (rad x) * b (dir x) / rad x - e x) =o[cocompact _]
      (fun x ↦ (rad x)⁻¹)) :
    (∀ d, rad d = 1 → b d = 0) ∧ ∀ x, u x = 0
  lap_zero {u e : V 3 → ℂ} (hu : ContDiff ℝ ∞ u)
    (hh : ∀ x, lap3 u x = 0)
    (he : MemLp e 2 volume)
    (hr : (fun x ↦ u x - e x) =o[cocompact _] (fun _ ↦ (1 : ℝ))) :
    ∀ x, u x = 0
  planeWave_rad {k : ℤ} (hk : k ≠ 0) {p : V 3 → ℂ}
    (hp : ∀ d, rad d = 1 → ContDiffAt ℝ ∞ p d) :
    let a := fun d ↦ (-2 * π * Complex.I / k) * p (-d)
    (fun x ↦ planeWave k p x - radWave k a (fun d ↦ -a (-d)) x) =O[cocompact _]
      (fun x ↦ (rad x ^ 2)⁻¹)

local notation "T" => ℝ × ℝ
local notation "X" => (ℝ × ℝ) × V 3

/-- Smooth family, flat at radial infinity (smooth by zero-extension in inverse
radius). This conveniently packages rapid decay with derivatives, locally uniformly
in the parameters. -/
structure RapidFamily (f : X → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  flat (t : T) {x : V 3} (hx : x ≠ 0) : ContDiffAt ℝ ∞
    (fun z : ℝ × X ↦ if 0 < z.1 then f (z.2.1, z.1⁻¹ • z.2.2) else 0)
    (0, t, x)

class HelmKernel : Prop where
  solve (k : ℤ) {f : X → ℂ} (hf : RapidFamily f) :
    ∃ u : X → ℂ, ∃ B : ℝ × X → ℂ,
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ B ∧
      (∀ t x, helm k (fun y ↦ u (t, y)) x = f (t, x)) ∧
      (∀ t, (∀ x, f (t, x) = 0) → ∀ x, u (t, x) = 0) ∧
      (∀ t (r : ℝ), 0 < r → ∀ d, rad d = 1 →
        u (t, r • d) = r⁻¹ • (oscK (-k) r * B (r⁻¹, t, d)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar
