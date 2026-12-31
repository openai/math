module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Static end coordinates

Common collar for the bent quiet caps and the far region (Iq1–2, Ak, Ir,
and CLK L). Near spatial infinity use positive-mass Schwarzschild, and its
flat limit, in **double-null** coordinates going smoothly through Scri. Thus
we needn't match different choices of optical functions at the stationary
end. The corner itself is not in this chart. Instead we have scaling limits,
also across Scri, to all orders in the chart variables.

Use this chart either towards the future or towards the past (time-reversing
for the latter). In formulae here take the first convention. Metric sign
is −+++. Use the far coordinates

`p = (Y, x)`, with `x = ρ • θ ≠ 0`, `ρ = exp(-t)`, `Y = ρ*y`.

`y` and `t` are optical, respectively nonincreasing and nondecreasing along
future causal curves. Scri is `y = 0`. Curves at fixed `x` are outgoing null radial rays.
`ρ` is isotropic radius **on the initial time-symmetric surface** only. `m`
is the mass, `z = 2m/ρ` is small.

Main definitions:

* `Outer m x` and `Zone m p`: domain,
* `F m x`: `Y` on the initial surface,
* `h m`: unphysical metric with scale `y`,
* `B m R x`: `Y` on a bent initial surface reaching Scri,
* `bend m R`: associated change of coordinates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

/-- Outer radii. -/
def Outer (m : ℝ) (x : V 3) : Prop := 0 ≤ m ∧ 20000 * m < rad x

/-- Domain including extensions. -/
def Zone (m : ℝ) (p : V 4) : Prop :=
  Outer m (sp p) ∧ p 0 ∈ Ioo (-1/4) (9/4)

def z (m : ℝ) (x : V 3) : ℝ := 2 * m / rad x

namespace Raw

/-! ### Radial profiles

The relation to Schwarzschild coordinates is, for `Y > 0`,

`U = τ - star(m, r) = -star(m, areal(m, ρ))`

`V = τ + star(m, r) = 2 star(m,1/y)`

with Killing time `τ` and areal radius `r`; `star(m, r)` is `r*`. The factor
2 in the second formula applies **after** the tortoise change; this avoids
logs of the Scri defining function in the conformal metric. The logs of
singular arguments appear only via `-z log z`.
In particular the implicit relation for `L = y*r` is smooth through zero.
-/

def entropy (z : ℝ) : ℝ := -z * Real.log z
def areal (m ρ : ℝ) : ℝ := ρ * (1 + m / (2 * ρ)) ^ 2
def star (m r : ℝ) : ℝ := r + 2*m * Real.log (r - 2*m) + entropy (2*m)
def tort (z w : ℝ) : ℝ :=
  (1 + z/4)^2 + z * Real.log ((1 + z/4)^2 - z) + w

/-- Root near the order-one regime (a local Lambert-type function). -/
def root (a b : ℝ) : ℝ :=
  Classical.epsilon fun x => x ∈ Ioo (1/4) 4 ∧ x + a * Real.log x = b

/-- `star(m, ρ/F) = -U/2`. -/
def profF (z w : ℝ) : ℝ :=
  (z + root z (tort z w / 2 - w - z))⁻¹

/-- `2 star(m, L/y) = V-U`. -/
def profL (z w Y : ℝ) : ℝ :=
  z*Y + root (z*Y) (1-z*Y + Y * (tort z w / 2 + z * Real.log (1-z*Y)))

/-- `d star(m, areal(m, ρ)) / dρ`. -/
def alpha (z : ℝ) : ℝ := (1 + z/4)^3 / (1 - z/4)

def ang (p : V 4) : V 3 := dir (sp p)

def dt (p : V 4) : V 4 := tx 0 (-(rad (sp p))⁻¹ • ang p)
def dyScaled (p : V 4) : V 4 := Pi.single 0 1 + p 0 • dt p

def lat (z : ℝ) : ℝ := Real.smoothTransition (4 * z - 1)

end Raw

open Raw

/-- `Y` on the initial horizontal. -/
def F (m : ℝ) (x : V 3) : ℝ := profF (z m x) (entropy (z m x))

/-- Conformal areal radius. -/
def L (m : ℝ) (p : V 4) : ℝ :=
  profL (z m (sp p)) (entropy (z m (sp p))) (p 0)

/-- Double-null lapse coefficient. -/
def lap (m : ℝ) (p : V 4) : ℝ :=
  let z := z m (sp p)
  alpha z * (1 - z * p 0 / L m p) / (1 - z * p 0)

open scoped Matrix in
/-- Conformal metric:

`2 lap dt (dY + Y dt) + L² dθ²`.

Scale is `y`. -/
def h (m : ℝ) (p : V 4) : Mat 4 4 :=
  lap m p • (Matrix.vecMulVec (dt p) (dyScaled p) +
    Matrix.vecMulVec (dyScaled p) (dt p)) +
  (L m p ^ 2) • ((jacmat ang p)ᵀ * jacmat ang p)

def bottom (m : ℝ) (x : V 3) : V 4 := tx (F m x) x

/-- `Y` on a bent bottom, used in quiet conditions on a compact
cap. Take `R > 20000*m`. Equals `F` up to `ρ = 2R`, positive before
`ρ = 10R`, negative afterwards. The extension past `ρ = 10R` is
used so `s = B - Y` still gives a useful temporal coordinate through
the static region (`Y` at least `B` when `B` is positive) up to Scri. -/
def B (m R : ℝ) (x : V 3) : ℝ :=
  let a := R / rad x
  lat a * F m x + (1 - lat a) * (a - 1/10)

/-- Involutive change of coordinates between `(Y, x)` and `(s, x)`. -/
def bend (m R : ℝ) (p : V 4) : V 4 := tx (B m R (sp p) - p 0) (sp p)

@[simp] lemma bottom_zero (m : ℝ) (x : V 3) : bottom m x 0 = F m x := rfl

@[simp] lemma sp_bottom (m : ℝ) (x : V 3) : sp (bottom m x) = x := sp_tx ..

@[simp] lemma bend_zero (m R : ℝ) (p : V 4) :
    bend m R p 0 = B m R (sp p) - p 0 := rfl

@[simp] lemma sp_bend (m R : ℝ) (p : V 4) : sp (bend m R p) = sp p := sp_tx ..

@[simp] lemma bend_bend (m R : ℝ) (p : V 4) : bend m R (bend m R p) = p := by
  simp [bend]

variable {m R : ℝ} {x : V 3} {p : V 4}

lemma Outer.rad_pos (hx : Outer m x) : 0 < rad x :=
  lt_of_le_of_lt (mul_nonneg (by norm_num) hx.1) hx.2

lemma Outer.ne_zero (hx : Outer m x) : x ≠ 0 := rad_pos_iff.mp hx.rad_pos

lemma Zone.outer (hp : Zone m p) : Outer m (sp p) := hp.1

lemma Zone.sp_ne (hp : Zone m p) : sp p ≠ 0 := hp.1.ne_zero

lemma Outer.eventually (hx : Outer m x) : ∀ᶠ x' in 𝓝 x, Outer m x' :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hx.2)).mono fun _ hy => ⟨hx.1, hy⟩

lemma Zone.eventually (hp : Zone m p) : ∀ᶠ p' in 𝓝 p, Zone m p' := by
  have spCont : ContinuousAt sp p := continuousAt_pi.mpr fun _ =>
    (continuous_apply _).continuousAt
  exact (spCont.eventually hp.outer.eventually).and
    ((continuous_apply _).continuousAt.eventually (isOpen_Ioo.mem_nhds hp.2))

lemma outer_zero : Outer 0 x ↔ x ≠ 0 := by simp [Outer]

lemma F_eq {x' : V 3} (hx : rad x = rad x') : F m x = F m x' := by
  simp only [F, z, hx]

lemma B_eq {x' : V 3} (hx : rad x = rad x') : B m R x = B m R x' := by
  simp only [B, hx, F_eq hx]

lemma B_zero (m : ℝ) (x : V 3) : B m 0 x = -(1/10) := by
  have hl : lat 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  simp [B, hl]

lemma B_eq_F (hx : 0 < rad x) (hr : rad x ≤ 2 * R) : B m R x = F m x := by
  have hs : 1/2 ≤ R / rad x := (le_div_iff₀ hx).mpr (by linarith)
  have hl : lat (R / rad x) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp [B, hl]

lemma B_tail (hx : 0 < rad x) (hr : 4 * R ≤ rad x) :
    B m R x = R / rad x - 1/10 := by
  have hs : R / rad x ≤ 1/4 := (div_le_iff₀ hx).mpr (by linarith)
  have hl : lat (R / rad x) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [B, hl]

/-! ### Homotheties -/

/-- Spatial dilation. -/
def dil (c : ℝ) (p : V 4) : V 4 := tx (p 0) (c • sp p)

@[simp] lemma dil_zero (c : ℝ) (p : V 4) : dil c p 0 = p 0 := rfl

@[simp] lemma sp_dil (c : ℝ) (p : V 4) : sp (dil c p) = c • sp p := sp_tx ..

lemma dil_tx (c Y : ℝ) (x : V 3) : dil c (tx Y x) = tx Y (c • x) := by
  simp [dil]

variable {c : ℝ}

lemma outer_smul (hc : 0 < c) : Outer (c*m) (c • x) ↔ Outer m x := by
  rw [Outer, Outer, rad_smul, abs_of_pos hc, mul_left_comm (20000 : ℝ) c,
    mul_lt_mul_iff_right₀ hc, mul_nonneg_iff_of_pos_left hc]

lemma zone_dil (hc : 0 < c) : Zone (c*m) (dil c p) ↔ Zone m p := by
  rw [Zone, Zone, sp_dil, dil_zero, outer_smul hc]

lemma z_smul (hc : 0 < c) : z (c*m) (c • x) = z m x := by
  rw [z, z, rad_smul, abs_of_pos hc, mul_left_comm (2 : ℝ) c,
    mul_div_mul_left _ _ hc.ne']

lemma F_smul (hc : 0 < c) : F (c*m) (c • x) = F m x := by
  rw [F, F, z_smul hc]

lemma L_dil (hc : 0 < c) : L (c*m) (dil c p) = L m p := by
  rw [L, L, sp_dil, dil_zero, z_smul hc]

lemma lap_dil (hc : 0 < c) : lap (c*m) (dil c p) = lap m p := by
  simp only [lap, sp_dil, dil_zero, z_smul hc, L_dil hc]

lemma B_smul (hc : 0 < c) : B (c*m) (c*R) (c • x) = B m R x := by
  simp only [B, rad_smul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne', F_smul hc]

lemma bottom_smul (hc : 0 < c) : bottom (c*m) (c • x) = dil c (bottom m x) := by
  rw [bottom, bottom, F_smul hc, dil_tx]

lemma bend_dil (hc : 0 < c) : bend (c*m) (c*R) (dil c p) = dil c (bend m R p) := by
  rw [bend, bend, sp_dil, dil_zero, B_smul hc, dil_tx]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static
