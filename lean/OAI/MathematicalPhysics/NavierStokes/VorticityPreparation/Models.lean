module

public import OAI.Analysis.Calculus.Gevrey.Definition
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.VectorCalculus.PlanarTurns
public import OAI.Analysis.AsymptoticField.Hyperfinite.ExcursionAddresses
import OAI.Analysis.Calculus.JetBounds.Taylor
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Gevrey


open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.VortexWinding

open Set Filter
open scoped Real Topology FastVector Pointwise

/-! ## Tube geometry -/

/-- The tube of transverse half-widths `a`, `b`, using the infinite cyclic cover. -/
def tube (a b : ℝ) : Set R3 := {p | |p 0| < a ∧ |p 1| < b}

def ctube (a b : ℝ) : Set R3 := {p | |p 0| ≤ a ∧ |p 1| ≤ b}

def period (k : ℤ) : R3 := !₂[0, 0, k]

/-- Identifications on the cover. -/
def Rel (p q : R3) : Prop := ∃ k : ℤ, q = p + period k

/-- An embedding of a tube in physical space. -/
structure TubeChart (a b : ℝ) (F : R3 → R3) : Prop where
  gev : GevreyOn F (tube a b)
  det : ∀ p ∈ tube a b, 0 < (fderiv ℝ F p).det
  eq : ∀ p ∈ tube a b, ∀ q ∈ tube a b, F p = F q ↔ Rel p q

def TubeVolume (a b : ℝ) (F : R3 → R3) : Prop :=
  ∀ p ∈ tube a b, (fderiv ℝ F p).det = 1

def radius (y : ℝ) : ℝ := Real.sqrt (1 + y / π)

/-- Volume circular coordinates of period one. -/
def volumeCoordinates (p : R3) : R3 :=
  !₂[p 0, radius (p 1) * Real.cos (2 * π * p 2), radius (p 1) * Real.sin (2 * π * p 2)]

/-- The model winding, on a lift to the infinite cyclic cover.
The degrees `d e` allow isotropic or anisotropic windings.
The loss `b` per step can be independent of these degrees (`exists_single_vol`). -/
def coil (b : ℝ) (d e : ℕ) (c : ℝ → R2) (p : R3) : R3 :=
  !₂[p 0 / (b * d) + c (p 2) 0, p 1 / (b * e) + c (p 2) 1, (d : ℝ) * e * p 2]

/-! ## Single winding step

Paper I, "Winding a tube and controlling its exterior".
We use a variant of the construction with a particularly simple complement rule.

* `disk` is a solid cylinder, `room` the solid torus (circ-chart of half-width 1).
* `f` embeds the disk strictly into itself, winding the room.
* On the recurrent part of the complementary cavity, `f` is locally
  affine diagonal: the exterior rates appear directly.
-/

/-- The meridional y-coordinate. -/
def level (p : R3) : ℝ := π * ((p 1) ^ 2 + (p 2) ^ 2 - 1)

def disk : Set R3 := {p | |p 0| ≤ 1 ∧ level p ≤ 1}

def room : Set R3 := {p | |p 0| ≤ 1 ∧ |level p| ≤ 1}

/-- An access line, for connecting two rooms later on. -/
def rail : Set R3 := {p | p 1 = 1 ∧ p 2 = 0}

def barLin (b B : ℝ) (d e : ℕ) (v : R3) : R3 :=
  !₂[v 0 / (b ^ 2 * B ^ 2 * d * e), B * d * v 1, B * e * v 2]

structure SingleRaw (b B : ℝ) (d e : ℕ) (c : ℝ → R2) (f : R3 → R3) : Prop where
  b_ge : 100 ≤ b
  B_ge : 1 ≤ B
  d_pos : 0 < d
  e_pos : 0 < e
  gev : GevreyOn f disk
  inj : InjOn f disk
  det_pos : ∀ p ∈ disk, 0 < (fderiv ℝ f p).det
  maps : ∀ p ∈ disk, |f p 0| < 1 ∧ level (f p) < 1
  access : ∀ p ∈ disk, f p ∈ rail ↔ p ∈ rail
  wind : ∀ p ∈ ctube 1 1, ∀ᶠ q in 𝓝 p, f (volumeCoordinates q) = volumeCoordinates (coil b d e c q)
  bar : ∀ p ∈ disk, level (f p) ≤ -1 → ∀ᶠ q in 𝓝 p, f q = f p + barLin b B d e (q - p)
  gev_c : LocallyGevrey c
  periodic : Function.Periodic c 1
  bound : ∀ z, ‖c z‖ ≤ 3 / 10
  mark : ∀ᶠ z in 𝓝 (0 : ℝ), c z = 0
  slope (z) : ‖deriv c z‖ ≤ B * (d : ℝ) * e

structure SingleVol (b B : ℝ) (d e : ℕ) (c : ℝ → R2) (f : R3 → R3) : Prop
    extends SingleRaw b B d e c f where
  det : ∀ᶠ x in 𝓝ˢ disk, (fderiv ℝ f x).det = 1 / b ^ 2

/-- Realization in a body `D`, to be enlarged uniformly by factor `L`.
This support condition is important: repeating the motion at increasing scales,
a point is fixed up to its first entrance in the enlarged body. -/
structure BodyMove (D : Set R3) (L : ℝ) (f : R3 → R3) (M : Motion) : Prop where
  move : M.IsMove
  gev : M.IsGevrey
  supp : ∃ S, IsCompact S ∧ S ⊆ interior (L • D) ∧ M.SupportedIn S
  endpoint : ∀ᶠ x in 𝓝ˢ D, M 1 x = L • f x

/-! ## Normalized iteration -/

/-- Prefix endpoint map through a series of rotated conjugates. -/
def rollAng (M : Motion) (L : ℝ) (θ : ℕ → ℝ) : ℕ → Motion :=
  Motion.endpoints (fun i => (M.conjOrtho (Coil.spin (θ i))).dilate (L ^ i))

def rollPlain (M : Motion) (L : ℝ) : ℕ → Motion :=
  Motion.endpoints (fun i => M.dilate (L ^ i))

namespace Flux

/-- Normalized step. -/
def next (M : Motion) (L : ℝ) (x : R3) := L⁻¹ • M 1 x

/-- Accumulating a rate by multiplication along the normalized dynamics. -/
def accum (M : Motion) (L : ℝ) (f : R3 → ℝ) (j : ℕ) (x : R3) :=
  ∏ i ∈ Finset.range j, f ((next M L)^[i] x)

end Flux

/-! ## Cap winding model

Variant for the winding and traverse (`geom:cap`; used for II unwinding).
The gate is a smooth bump in physical coordinates, positive on trusted
points. The step returns such points to where it equals one. The fast
zone contains both ends of the inserted traverse. -/

structure Cap where
  M : Motion
  gate : R3 → ℝ
  off : R3 → ℝ
  q : R3 → ℝ
  fast : Set R3
  slow : Set R3
  η : ℝ
  β : ℝ
  scale : ℝ
  C : ℝ

namespace Cap

def source (W : ℝ) := ctube W W ∩ {p | |p 2| ≤ 2}

variable (c : Cap)

def step (L : ℝ) := Flux.next c.M L

/-- Lift in room coordinates. The field `off` supplies an offset to
the default degree-times-angle. On the trusted set the rate
field `q` is both the longitude derivative and a billing rate
for Warp on this trajectory. -/
def lift (L d : ℝ) (p : R3) : R3 :=
  let x := c.step L (volumeCoordinates p)
  !₂[x 0, level x, d ^ 2 * p 2 + c.off (volumeCoordinates p)]

def roll (L : ℝ) := rollPlain c.M L

/-- Feeding in a traverse. The field `scale` specifies physical scale of the insertion. -/
def feed (p : R3) : R3 :=
  !₂[2 + 1.124 * p 2 + c.η * p 0, c.η * p 1, c.β * p 2]

def expansion (L : ℝ) := Flux.accum c.M L c.q

structure Law (W b L K d : ℝ) : Prop where
  move : c.M.IsMove
  gev : c.M.IsGevrey
  supp : ∃ S, IsCompact S ∧ c.M.SupportedIn S
  gev_gate : LocallyGevrey c.gate
  gev_off : LocallyGevrey c.off
  supp_gate : HasCompactSupport c.gate
  supp_off : HasCompactSupport c.off
  gate_mem (x : R3) : c.gate x ∈ Icc 0 1
  bound {p : R3} : 0 < c.gate (volumeCoordinates p) → p ∈ ctube 8 2
  next {x} : 0 < c.gate x → c.gate (c.step L x) = 1
  lift_eq {p} : 0 < c.gate (volumeCoordinates p) → volumeCoordinates
    (c.lift L d p) = c.step L (volumeCoordinates p)
  longitude {p} : 0 < c.gate (volumeCoordinates p) →
    ∀ v, fderiv ℝ (c.lift L d) p v 2 = c.q (volumeCoordinates p) * v 2
  transverse {p} : 0 < c.gate (volumeCoordinates p) →
    ∀ v : R3, v 2 = 0 → fderiv ℝ (c.lift L d) p v = (b * √(c.q (volumeCoordinates p)))⁻¹ • v
  q_mem {x} : 0 < c.gate x → c.q x ∈ Icc 1 (K * d ^ 2)
  q_le {x} : 0 < c.gate x → c.step L x ∉ c.fast → c.q x ≤ K
  fast {x} : 0 < c.gate x → x ∈ c.fast →
    c.step L x ∈ c.fast ∧ ∀ᶠ y in 𝓝 x, c.q y = d ^ 2
  slow {x} : 0 < c.gate x → x ∈ c.slow → c.step L x ∈ c.slow ∧ c.q x = 1
  η_mem : c.η ∈ Ioc 0 1
  β_mem : c.β ∈ Ioc 0 1
  scale_pos : 0 < c.scale
  feed_gate {p} : p ∈ source W → c.gate (volumeCoordinates (c.feed p)) = 1
  feed_fast {p} : p ∈ source W → 0.895 ≤ |p 2| → volumeCoordinates (c.feed p) ∈ c.fast
  feed_slow {p} : p ∈ source W → |p 2| ≤ 0.88 → volumeCoordinates (c.feed p) ∈ c.slow
  insertion (O : R3 ≃ₗᵢ[ℝ] R3) (h : O.toLinearEquiv.toLinearMap.det = 1) :
    ∃ T : Motion, T.IsMove ∧ T.IsGevrey ∧ (∃ S, IsCompact S ∧ T.SupportedIn S) ∧
      ∀ᶠ p in 𝓝ˢ (source W), T 1 (O p) = c.scale • volumeCoordinates (c.feed p)
  one_le_C : 1 ≤ c.C
  warp (j : ℕ) (x : R3) :
    ∃ l r : ℝ,
      l ≤ (K * d ^ 2) ^ j ∧ r ≤ (K * d ^ 2) ^ j ∧ l * r ≤ (K * d ^ 3) ^ j ∧
      (0 < c.gate x → l = c.expansion L j x ∧ r = √l) ∧
      ∀ t : ℝ, (c.roll L j).Warp t x (c.C * K ^ j) l r

end Cap

/-! ## Winding with two rooms

Same prescription on both rooms, ambient rates under arbitrary rotations.
Here not prescribing any bridge behavior. -/

structure Twin where
  d : ℕ
  b : ℕ
  L : ℕ
  K : ℝ
  M : Motion
  c : ℝ → R2

namespace Twin

def location (second : Bool) : R3 := if second then !₂[4, 0, 0] else 0

def chart (second : Bool) (p : R3) := location second + volumeCoordinates p

variable (T : Twin)

/-- Winding degree. -/
def m := T.d ^ 2

def wind := coil T.b T.d T.d T.c

structure Law (k : ℕ) : Prop where
  L_large : 10 ≤ T.L
  b_large : 100 ≤ T.b
  scale : T.L ^ 3 = T.b ^ 2
  d_large : 3 ≤ T.d
  degree : k ≤ T.m
  b_small : T.b ^ k ≤ T.m
  K_ge : 1 ≤ T.K
  K_small : T.K ^ k ≤ T.m
  move : T.M.IsMove
  gev : T.M.IsGevrey
  supp : T.M.SupportedIn (Metric.closedBall 0 (6 * T.L))
  gev_c : LocallyGevrey T.c
  periodic : Function.Periodic T.c 1
  bound : ∀ z, ‖T.c z‖ ≤ 0.305
  mark : ∀ᶠ z in 𝓝 (0 : ℝ), T.c z = 0
  endpoint (i) : ∀ p ∈ ctube 1 1, ∀ᶠ q in 𝓝 p,
    T.M 1 (chart i q) = (T.L : ℝ) • chart i (T.wind q)
  warp (θ : ℕ → ℝ) (j : ℕ) (x : R3) :
    ∃ l r : ℝ, l ≤ (T.m : ℝ) ^ j ∧ r ≤ (T.m : ℝ) ^ j ∧
      l * r = ((T.m : ℝ) * T.d) ^ j ∧
      (∀ i, ∀ p ∈ ctube 1 1, x = chart i p → l = (T.m : ℝ) ^ j) ∧
      ∀ t, (rollAng T.M T.L θ j).Warp t x (T.K ^ j) l r

end Twin

/-! ### Stacks

We use stacks in axis-2 placement, i.e., the whole model conjugated
by `cyc3`. In either placement the angle convention at each descent is
*absolute*, as in Spot.

`tilt` is the physical rotation: after subtracting it to enter the
model, longitude is the original longitude times degree so far,
plus the requested angle. Thus each transverse winding contribution
depends on its own requested angle, not other ones. `off` is the
resulting longitudinal bias. `folded` gives cumulative chart formula
for either room.
-/

def circZ (p : R3) := cyc3 (volumeCoordinates p)

namespace Twin
variable (t : Twin)

/-- Step in the axis-2 placement. -/
def sail := t.M.conjOrtho cyc3

/-- Transverse scale. -/
def scale : ℝ := ((t.b : ℝ) * t.d)⁻¹

/-- Cumulative endpoints, zero angles. Constant in time. -/
def stack (n : ℕ) := (rollPlain t.M t.L n).conjOrtho cyc3

open Analysis.AsymptoticField.Hyperfinite

def off (l : List Ang) : ℝ :=
  ∑ i ∈ Finset.range l.length, ((t.m : ℝ) - 1) * Ang.real l[i]!

def tilt (l : List Ang) (θ : Ang) : ℝ := t.off l - Ang.real θ

def turns (l : List Ang) (i : ℕ) : ℝ := t.tilt (l.take i) l[i]!

def ambient (l : List Ang) : Motion :=
  (rollAng t.M t.L (t.turns l) l.length).conjOrtho cyc3

def memory (l : List Ang) (z : ℝ) : R2 :=
  ∑ i ∈ Finset.range l.length,
    (t.scale ^ (l.length - 1 - i)) • t.c ((t.m : ℝ) ^ i * z + Ang.real l[i]!)

def folded (l : List Ang) (p : R3) : R3 :=
  !₂[t.scale ^ l.length * p 0 + t.memory l (p 2) 0,
     t.scale ^ l.length * p 1 + t.memory l (p 2) 1,
     (t.m : ℝ) ^ l.length * p 2 + t.off l]

end Twin
end VorticityPreparation.VortexWinding

/-! ## Bridges and split -/

namespace VorticityPreparation.Asymptotic.Wind

/-- Code specifying the selected rooms on certain longitude arcs and
the desired rotations upon each visit to room A. -/
structure Cast where
  k : ℕ
  d : ℕ
  dir : Fin k → ℝ
  k_odd : Odd k
  d_odd : Odd d
  d_ge : 7 ≤ d

def Cast.degree (c : Cast) : ℕ := c.k * c.d

theorem Cast.pos (c : Cast) : 0 < c.degree := mul_pos c.k_odd.pos c.d_odd.pos

end VorticityPreparation.Asymptotic.Wind
namespace VorticityPreparation.VortexWinding

open Set
open Asymptotic.Wind (Cast)
open scoped FastVector

/-- A larger network (in common meridian coordinates) joining the two rooms.
Warmth > 0 marks trusted labels; spine gives their itineraries through
*unrotated* stacks. Both fields extended globally for interpolation.
We only require the enhanced rules here, not for general rotated stacks. -/
structure Ward where
  warm : R3 → ℝ
  spine : ℕ → R3 → R3

namespace Ward
variable (w : Ward)

def zone : Set R3 := {p | 0 < w.warm p}

def heart : Set R3 := {p | w.warm p = 1 ∧ p 0 ∈ Icc (-0.32) 4.32 ∧ |p 1| ≤ 0.32}

structure Spine (t : Twin) (n : ℕ) (P : ℝ) : Prop where
  jet (k p) (i : Fin 3) (hi : i ≠ 2) :
    JetBoundAt k 2 (1 / (P * t.K ^ n * (t.m : ℝ) ^ n)) (fun x => w.spine n x i) p P
  shift (p i) : w.spine n (p + period i) = w.spine n p + (t.m : ℝ) ^ n • period i
  longitude (p) : w.spine n p 2 = (t.m : ℝ) ^ n * p 2
  horizontal (p) (hp : p ∈ w.zone) (v : R3) (hv : v 2 = 0) :
    (fderiv ℝ (w.spine n) p) v = t.scale ^ n • v
  placed (p) (hp : p ∈ w.zone) :
    rollPlain t.M t.L n 1 (volumeCoordinates p) = (t.L : ℝ) ^ n • volumeCoordinates (w.spine n p)
  heart : 0 < n → MapsTo (w.spine n) w.zone w.heart
  base (p) (hp : p ∈ w.zone) : n = 0 → w.spine n p = p
  warp (p) (hp : p ∈ w.zone) (s) :
    (rollPlain t.M t.L n).Warp s (volumeCoordinates p) (t.K ^ n) ((t.m : ℝ) ^ n) ((t.d : ℝ) ^ n)

variable {w} in
theorem Spine.image {t : Twin} {n : ℕ} {P : ℝ} (h : w.Spine t n P) :
    MapsTo (w.spine n) w.zone w.zone := by
  intro p hp
  rcases n.eq_zero_or_pos with rfl | hn
  · rwa [h.base p hp rfl]
  rw [zone, mem_ofPred_eq, (h.heart hn hp).1]
  exact zero_lt_one

/-- P pays arbitrary fixed costs, e.g., for the warmth and motion themselves. -/
structure Law (t : Twin) (P : ℝ) : Prop where
  move : t.M.Bound P
  mark (z) : |z| ≤ 1 / P → t.c z = 0
  warm_jet (k p) : JetBoundAt k 2 (1 / P) w.warm p P
  warm_range (p) : w.warm p ∈ Icc 0 1
  warm_shift (p i) : w.warm (p + period i) = w.warm p
  warm_room (b) (p) (hp : p ∈ ctube 1 1) : w.warm (Twin.location b + p) = 1
  box (p) (hp : p ∈ w.zone) : p 0 ∈ Icc (-1.1) 5.1 ∧ |p 1| ≤ 1.1
  spine (n) : w.Spine t n P

variable {w} in
theorem Law.P_ge {t : Twin} {P : ℝ} (h : w.Law t P) : 1 ≤ P := h.move.one_le

end Ward

structure Split where
  scale : ℝ
  shrink : ℝ
  angle : ℝ → ℝ
  offset : ℝ → R3
  move : Motion

namespace Split
variable (s : Split)

/-- Transfer a tube to the joint network, mailing slots to the first room
with prescribed rotations and much of the remainder to the second room. -/
def place (c : Cast) (p : R3) : R3 :=
  let q := s.shrink • Coil.spinZ (s.angle (p 2)) p + s.offset (p 2)
  !₂[q 0, q 1, c.degree * p 2]

def atSlot (c : Cast) (i : Fin c.k) (a b z : ℝ) : Prop :=
  ∃ n : ℤ, (c.degree : ℝ) * (z - n) - c.d * (i.val : ℝ) ∈ Icc a b

structure Law (w : Ward) (c : Cast) : Prop where
  scale_ge : 1 ≤ s.scale
  shrink_pos : 0 < s.shrink
  det : s.scale ^ 3 * s.shrink ^ 2 * c.degree = 1
  angle_reg : LocallyGevrey s.angle
  offset_reg : LocallyGevrey s.offset
  angle_periodic : Function.Periodic s.angle 1
  offset_periodic : Function.Periodic s.offset 1
  isMove : s.move.IsMove
  gev : s.move.IsGevrey
  support : ∃ S, IsCompact S ∧ s.move.SupportedIn S
  placed (p) (hp : p ∈ ctube 1.3 1.3) :
    s.move 1 (volumeCoordinates p) = s.scale • volumeCoordinates (s.place c p)
  heart : MapsTo (s.place c) (ctube 1.3 1.3) w.heart
  left (p) (hp : p ∈ ctube 1.3 1.3) (i) :
    atSlot c i 0.2 0.8 (p 2) → s.place c p ∈ ctube 0.4 0.4
  right (p) (hp : p ∈ ctube 1.3 1.3) :
    (∀ i, ¬atSlot c i (-0.1) 1.1 (p 2)) →
      s.place c p - Twin.location true ∈ ctube 0.4 0.4
  angle_eq (z) (i) : atSlot c i (-1.1) 2.1 z → s.angle z = c.dir i

end Split

/-- Segregate a tiny traversal into the two rooms. -/
def Ward.Traverse (w : Ward) (t : Twin) : Prop :=
  ∃ y : ℝ, ∃ r > 0, ∀ p ∈ Metric.closedBall (!₂[2, y, 0] : R3) r,
    p ∈ w.zone ∧ ∀ n : ℕ,
      ((t.m : ℝ) ^ n * p 2 ≤ -1 → w.spine n p ∈ ctube 0.4 0.4) ∧
      (1 ≤ (t.m : ℝ) ^ n * p 2 → w.spine n p - Twin.location true ∈ ctube 0.4 0.4)

/-! ## A common structure of various transfers -/

open scoped ContDiff

/-- Map multiplying longitude by a constant and acting on each meridian
slice with derivative a scalar. We use this geometry both in the
winding system and for label transfers, e.g. the T chart insertion in Ascent.

Smoothness and the longitude formula are global (we've extended the maps
from the actual apertures); the meridian rule is required on `s`. It
concerns the **derivative** because we may have different translations
on different components. -/
structure Triangular (f : R3 → R3) (s : Set R3) (a b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  third (x : R3) : f x 2 = b * x 2
  horizontal (x : R3) : x ∈ s → ∀ v : R3, v 2 = 0 → fderiv ℝ f x v = a • v

namespace Triangular

variable {f : R3 → R3} {a b : ℝ} {s t : Set R3} (h : Triangular f s a b)
include h

theorem diff (x : R3) : DifferentiableAt ℝ f x := h.smooth.differentiable (by simp) x

theorem seq {g c d} (k : Triangular g t c d) (m : MapsTo f s t) :
    Triangular (g ∘ f) s (a * c) (b * d) where
  smooth := k.smooth.comp h.smooth
  third x := by rw [Function.comp_apply, k.third, h.third]; ring
  horizontal x hx v hv := by
    rw [fderiv_comp x (k.diff _) (h.diff _), ContinuousLinearMap.comp_apply,
      h.horizontal x hx _ hv, map_smul, k.horizontal _ (m hx) _ hv, smul_smul]

theorem chord (cv : Convex ℝ t) (i : t ⊆ s) {x y} (hx : x ∈ t) (hy : y ∈ t)
    (hz : y 2 = x 2) : f y = f x + a • (y - x) := by
  let A := a • ContinuousLinearMap.id ℝ R3
  have e : ‖(f y - A y) - (f x - A x)‖ ≤ 0 := by
    apply norm_sub_along_segment (fun _ _ => (h.diff _).sub A.differentiableAt)
    intro z hz'
    rw [((h.diff z).hasFDerivAt.sub A.hasFDerivAt).fderiv, sub_apply,
      h.horizontal _ (i (cv.segment_subset hx hy hz')) _ (by simp [hz])]
    simp [A]
  rw [sub_sub_sub_comm, ← map_sub, norm_le_zero_iff, sub_eq_zero, sub_eq_iff_eq_add'] at e
  exact e

end Triangular

end VorticityPreparation.VortexWinding

end

end OAI.MathematicalPhysics.NavierStokes
