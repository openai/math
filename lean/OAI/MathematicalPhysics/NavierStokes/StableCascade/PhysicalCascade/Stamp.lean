module

public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.MathematicalPhysics.NavierStokes.Restart.IV.Age.Clock.ExistenceInterval
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.Analysis.AsymptoticField.Growth
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameDefinition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The budget and seals

Scales, placement target and masks for slot physics (IV). We work at the
real index `i`; good-index laws will hold on a large set. Budgets are
*uniform*, notably in the number of rooms, labels and slices. Most written
in terms of hierarchies of powers of the scale parameter; also finer
than all powers ("rapid"), e.g., stretched exponentials.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set
variable [Scale] [p : Params]

/-! ## Scales -/

abbrev m : ℕ := 1000000
abbrev maxAge : ℕ := Expo.portWidth + 1
abbrev active : ℕ := Expo.activeWidth
abbrev pad : ℝ := 1 / (10 ^ 5 * Expo.portWidth)

/-- Slot scale ratio `N`. -/
abbrev ratio := scalePower HarmonicTransfer.Ex.N

/-- Aperture radius. -/
abbrev rc := scalePower HarmonicTransfer.Ex.Rc

/-- A smaller aperture radius with clearance. -/
abbrev acr (d : ℚ) := scalePower (HarmonicTransfer.Ex.Rc - p.S d)

/-- Minus the pole velocity (in slot units). -/
def boost (i : ℕ) : R3 :=
  (scalePower (HarmonicTransfer.Ex.N + HarmonicTransfer.Ex.Rc + HarmonicTransfer.Ex.Bd) i) • unitVec 2

/-- Location of the incoming cavity (nominal child center). -/
def pole (i : ℕ) (t : ℝ) := (1 - t) • boost i

abbrev lastTime (i : ℕ) := IV.Age.Clock.last (ratio i)

abbrev cash (d : ℚ) := scalePower (p.S d)
abbrev big (d : ℚ) := scalePower (p.B d)

abbrev xFund := cash 165
abbrev yFund := cash 155

/-- Power of inverse root viscosity. -/
abbrev vpow (d : ℝ) := scalePower (Expo.visc * d)
abbrev high (d : ℚ) := vpow (p.B d)
abbrev chilly (d : ℝ) (i : ℕ) := Real.exp (-(vpow d i))

/-! Stretched-exponential errors, e.g., for through-slice comparisons. -/

section
open Filter
variable {a : ℝ}

omit p in
theorem rapid_exp_neg (ha : 0 < a) :
    Rapid (fun i => Real.exp (-scalePower a i)) := by
  intro b
  have h := ((isLittleO_log_rpow_atTop ha).const_mul_left (-b)).bound one_pos
  apply Growth.of_le_scalePower
  filter_upwards [Scale.tendsto.eventually h] with i hi
  change ‖_‖ ≤ 1 * ‖scalePower a i‖ at hi
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (scalePower_pos a i)] at hi
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.le_log_iff_exp_le (scalePower_pos ..)]
  change _ ≤ Real.log (Scale.n i ^ b)
  rw [Real.log_rpow (Scale.pos i)]
  exact neg_le.mp (neg_mul b _ ▸ (le_abs_self _).trans hi)

theorem rapid_chilly (ha : 0 < a) : Rapid (chilly a) :=
  rapid_exp_neg (mul_pos (p.B_pos _) ha)

theorem rapid_of_chilly {E : ℕ → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    {x : ∀ i, E i} (ha : 0 < a) (h : Ev i, ‖x i‖ ≤ chilly a i) : Rapid x :=
  (rapid_chilly ha).mono (h.mono fun _ hi => hi.trans (le_abs_self _))

end

open scoped FastVector

/-!
## Geometry budget: deviation from nominal placement

The position budget is a velocity budget too when checking predicted fields.
In placement through the issue poses only the spatial budget is relevant.
-/

def nominal (i : ℕ) (t : ℝ) : Frame where
  l := (ratio i)⁻¹
  R := 1
  c := pole i t
  u := -(boost i)
  pos := inv_pos_of_pos (scalePower_pos _ i)
  rot := IsRot.one

structure Aligned (f g : Frame) (ε : ℝ) : Prop where
  scale : |f.l - g.l| ≤ ε
  axes : ‖f.R - g.R‖ ≤ ε
  center : ‖f.c - g.c‖ ≤ ε

structure Tracking (f g : Frame) (ε : ℝ) : Prop extends Aligned f g ε where
  boost : ‖f.u - g.u‖ ≤ ε

/-- Spatial position. -/
abbrev Position (i : ℕ) (t : ℝ) (f : Frame) :=
  Aligned f (nominal i t) (vpow 0.1 i)⁻¹

/-- Also compare velocity. -/
abbrev Bearing (i : ℕ) (t : ℝ) (f : Frame) :=
  Tracking f (nominal i t) (vpow 0.1 i)⁻¹

/-!
## The seals

An almanac for all sessions. In world construction defined before the
meshing decisions; through a whole slot lifetime. `D` and `S` seal the
two chambers. Motion-relevant time spans here are **closed** intervals
even at corners, and even in the case of degeneration upon passage to
Colombeau fields. We only use the pocket mask from issue on.

No differentiability of masks is assumed or needed here. There is a
budget for drift; perturbations in stamp evaluation are safe even
through long strings of age seams.

`Almanac` is data; `Stamped` the good-index laws.
-/

def halo (r : ℝ) (x : R3) : ℝ := max 0 (min 1 (2 - ‖x‖ / r))

section
omit [Scale] p

lemma halo_range (r) (x) : halo r x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma halo_one {r x} (hr : 0 < r) (hx : ‖x‖ ≤ r) : 1 ≤ halo r x :=
  le_max_of_le_right (le_min le_rfl (by linarith only [(div_le_one hr).mpr hx]))

lemma halo_small {r x} (hr : 0 < r) (hx : halo r x ≠ 0) : ‖x‖ ≤ 2 * r := by
  apply (div_le_iff₀ hr).mp
  by_contra! h
  exact hx (max_eq_left (min_le_of_right_le (sub_nonpos.mpr h.le)))

end

abbrev sRad :=
  scalePower (HarmonicTransfer.Ex.N * (p.S 220 - 0.9999 * p.S 1040))
abbrev dRad :=
  scalePower (HarmonicTransfer.Ex.N * p.S 232)

/-- Q seals the slot, D the main chamber. -/
class Almanac where
  Q : ℕ → ℝ → R3 → ℝ
  D : ℕ → ℝ → R3 → ℝ

export Almanac (Q D)

/-- S seals the minus chamber. -/
def S (i : ℕ) (_ : ℝ) := halo (sRad i)

/-- Slot room-seal life. -/
abbrev season (i : ℕ) := Icc 0 (lastTime i)
abbrev pockets (i : ℕ) := Icc 1 (lastTime i)
abbrev wakes (i : ℕ) := Icc 0.13 (lastTime i)

/-- Pocket defined by the nominal child slot. -/
def E [Almanac] (i : ℕ) (t : ℝ) (x : R3) : ℝ :=
  Q i (IV.Age.Clock.up (ratio i) t) (ratio i • (x - pole i t))

structure InBounds (i : ℕ) (I : Set ℝ) (mask : ℝ → R3 → ℝ) (size : ℝ) : Prop where
  range {t x} : t ∈ I → mask t x ∈ Icc 0 1
  small {t x} : t ∈ I → 0.001 ≤ mask t x → ‖x‖ ≤ size
  near {t t' x x'} :
    t ∈ I → t' ∈ I → |t - t'| ≤ (big 286 i)⁻¹ → ‖x - x'‖ ≤ (big 286 i)⁻¹ →
      |mask t x - mask t' x'| ≤ pad

variable [Almanac]

class Stamped (i : ℕ) : Prop where
  q : InBounds i (season i) (Q i) (big 282 i)
  e : InBounds i (pockets i) (E i) (acr 1062 i)
  d : InBounds i (wakes i) (D i) (acr 1062 i)
  s : InBounds i univ (S i) (acr 1045 i)
  inscribed {t x} : t ∈ season i → ‖x‖ ≤ acr 1180 i → 0.999 ≤ Q i t x
  rounds {t} : t ∈ wakes i → t ≤ 0.30 + (cash 210 i)⁻¹ →
    D i t = halo (dRad i)
  separate {t x} : t ∈ pockets i → 0.001 ≤ D i t x → E i t x < 0.001

class Classic : Prop where
  good : Ev i, Stamped i

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
