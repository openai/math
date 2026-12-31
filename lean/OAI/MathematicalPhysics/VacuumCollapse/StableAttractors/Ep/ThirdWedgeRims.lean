module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstSafety

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Geometry at the radial levels and through wedges

Specification for epoch-scale working cylinders and play drums.
`Rims` collects:

* The giant width and three tiny scales with their ordering;
* `point`: geometry (`RimAt`) holding eventually for a single
  ordinary constant, including comparisons between levels and
  between charts (`pair`);
* All derivatives of `radial` subpower-bounded.

See `Work`, `Play` for definitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open scoped Dominance

@[expose] public section

open Wedge Set
open Cyl hiding radial

/-- Levels in use. -/
def levels : Set ℝ := Icc 0.1 100

section
variable [Epoch] [Cur]

/-- Test for a frame path to use with drum geometry. -/
structure Nearby (z : ℝ → Source.Pose cfg) : Prop where
  reg : COn 1 z univ
  close (t : ℝ) : dist (tape 1 z t) (tape 1 station.orbit.pose t) ≤ rimDelta ^ 3

/-- Geometric properties of one play drum. -/
structure WellPlayed (C : ℝ) (z : ℝ → Source.Pose cfg) (a : ℝ) (D : Drum) : Prop where
  sturdy : D.Sturdy C⁻¹
  full : Source.chart z '' D.full = work a
  inward (w : ℝ → Source.Pose cfg) : Nearby w → D.InwardImage (Source.chart w) C⁻¹
  guard (p : X 4) : p ∈ D.full →
    D.GuardsAt (rimDelta / C) (station.orbit.aligned p) p
  slack (p : X 4) : p ∈ D.full → ‖D.rel p‖ ≤ D.patch →
    D.v p ≤ C * (D.ρ p + rimDelta)
  cavity (p : X 4) : p ∈ D.full → ‖D.rel p‖ ≤ D.patch →
    D.hi (D.θ p) ≤ D.v p →
    |D.v p| + D.ρ p ≤ C * rimDelta ∧ ‖D.rel p‖ ≤ rimDelta ^ (0.7 * cfg.α)

/-- Smooth working horizon for a level; not necessarily null.
Thus work a described by `gap h ≤ 0`. -/
structure WorkGraph (a : ℝ) (h : Horizon) : Prop where
  const (x : X 4) : h x = h (X.cons (x 0) (ang (X.tail x)))
  reg (x : X 4) : 0 < rad x → CAt ⊤ h x
  range (x : X 4) : h x ∈ Ioo 0.23 0.27
  periodic : Periodic h Δ
  mem (x : X 4) : x ∈ work a ↔ gap h x ≤ 0

/-- Properties at each working level. -/
structure WorkProps (C a : ℝ) : Prop where
  closed : IsClosed (work a)
  gap_bound : ∀ x ∈ work a, gap (station.H .inner) x ≤ C * rimDelta
  small : work a ⊆ tube 0.3
  echo : Periodic (fun x => x ∈ work a) Δ
  cones : Aug.HCones (work a) C⁻¹
  graph : ∃ h : Horizon, WorkGraph a h
  /-- Margin into any larger level. -/
  margin (b : ℝ) : b ∈ levels → a < b → ∀ x ∈ work a,
    Metric.closedBall x ((b-a) * rimDelta / C) ⊆ interior (work b)
  /-- Stationary horizon, including inside. -/
  inside : ∀ x, gap (station.H .inner) x ≤ 0 →
    Metric.closedBall x (rimDelta / C) ⊆ interior (work a)

/-- Lab chart bounds. -/
structure FitsRim (C : ℝ) (z : ℝ → Source.Pose cfg) : Prop where
  valid (t : ℝ) : (z t).Valid
  lip (x y : X 4) : dist (Source.chart z x) (Source.chart z y) ≤ C * dist x y
  inv_lip (x y : X 4) : dist (Source.unchart z x) (Source.unchart z y) ≤ C * dist x y
  close (x : X 4) :
    dist (tape 1 (Source.chart z) x) (tape 1 station.orbit.phi x) ≤ C * rimDelta ^ 3

/-- Relations between two plays (different pose paths allowed). -/
structure RimPair (C a b : ℝ) (D E : Drum) : Prop where
  full : D.full ⊆ interior E.full
  wedge : D.wedge ⊆ E.wedge
  strict : D.wedge ∩ D.punct ⊆ interior E.wedge
  /-- Aperture shrinking at fixed algebraic order near axis. -/
  margin : ∀ p ∈ D.wedge ∩ D.punct,
    Metric.closedBall p ((b-a) * rimDelta / C * ‖D.rel p‖ ^ (2 * cfg.N))
      ⊆ E.wedge ∩ E.punct

/-- Effective radii and all drum geometry. The constant `C` will be ordinary. -/
structure RimAt (C : ℝ) : Prop where
  one_le : 1 ≤ C
  delta : 0 < rimDelta
  reg : COn ⊤ radial univ
  space (x : X 4) (k : Torus.Z 3) : radial (x + X.cons 0 (Torus.step k)) = radial x
  periodic : Periodic radial Δ
  lip (x y : X 4) : dist (radial x) (radial y) ≤ C * dist x y
  outer (x : X 4) : ‖X.tail x‖ ≤ Real.pi → 1 ≤ rad x → 0.74 ≤ radial x
  inner (x : X 4) : rad x ≤ 0.5 → radial x ≤ 0.3
  overlap (x : X 4) : rad x ∈ Icc 0.499 1.01 → radial x = rad x - 0.25
  slope (x : X 4) : x ∈ tube 1 → 0.1 * rimDelta ≤ radial x →
    C⁻¹ ≤ fderiv ℝ radial x (Cyl.radial x)
  speed (x : X 4) : x ∈ tube 1 → 0.1 * rimDelta ≤ radial x →
    ∀ g : Mat 4, dist g (station.G .inner x) ≤ rimDelta / C → Temporal g →
    ∀ v : X 4, v 0 = 1 → Future g dtCov v →
      radial x / C ≤ fderiv ℝ radial x v
  work : ∀ a ∈ levels, WorkProps C a
  station_near : Nearby station.orbit.pose
  fits {z} : Nearby z → FitsRim C z
  play {z} : Nearby z → ∀ a ∈ levels, WellPlayed C z a (Ep.play (Source.chart z) a)
  pair {z w} : Nearby z → Nearby w → ∀ a ∈ levels, ∀ b ∈ levels,
    a < b → (z = w ∨ a + rimDelta ≤ b) →
    RimPair C a b (Ep.play (Source.chart z) a) (Ep.play (Source.chart w) b)
  echo (a : ℝ) : Periodic (drum a).r Δ
  drum_inside : ∀ a ∈ levels, ∀ x, gap (station.H .inner) x ≤ 0 →
    station.orbit.psi x ∈ (drum a).wedge

end

/-- Scale choices and geometry in good epochs. -/
structure Rims [Epoch] : Prop where
  widthPos : Ev (1 ≤ rimWidth)
  widthLarge (x : ℝ) : Ev (x ≤ rimWidth)
  widthSlow (i : ℕ) : Ev ((slow i : ℝ) ≤ rimWidth)
  widthSafe (n : ℕ) : Ev (|safety| ^ n ≤ rimWidth)
  widthMag : K.Mag 0 rimWidth
  patchPos : Ev (0 < rimPatch)
  patchCv : Cv rimPatch 0
  patchSmall (n : ℕ) : Ev (rimPatch ≤ rimWidth⁻¹ ^ n)
  patchMag : K.Mag 0 rimPatch
  deltaPos : Ev (0 < rimDelta)
  deltaCv : Cv rimDelta 0
  deltaSmall (n : ℕ) : Ev (rimDelta ≤ rimPatch ^ n)
  deltaMag : K.Mag 0 rimDelta
  tailPos : Ev (0 < rimTail)
  tailCv : Cv rimTail 0
  tailSmall (n : ℕ) : Ev (rimTail ≤ rimDelta ^ n)
  tailMag : K.Mag 0 rimTail
  point : ∃ C : ℝ, Ev (RimAt C)
  derivatives (w : List (Fin 4)) (x : ℋ (X 4)) : K.Bd 0 (pds w radial x)

/-! ## Basic accessors -/

variable [Epoch]

theorem RimAt.bound_pos [Cur] {C : ℝ} (h : RimAt C) : 0 < C := zero_lt_one.trans_le h.one_le

namespace Rims
variable (h : Rims)
include h

theorem point_pos : ∃ C > (0 : ℝ), Ev (RimAt C) :=
  let ⟨C, r⟩ := h.point
  ⟨C, Ev.const_iff.mp (r.mono fun r => r.bound_pos), r⟩

theorem near_station : Ev (Nearby station.orbit.pose) :=
  let ⟨_, r⟩ := h.point
  r.mono fun r => r.station_near

theorem delta_slack {a b : ℝ} (hab : a < b) : Ev (a + rimDelta ≤ b) := by
  exact (h.deltaCv.const_add a).eventually (ge_mem_nhds (by simpa using hab))

variable {z : ℋ (ℝ → Source.Pose cfg)} (hz : Ev (Nearby z))
include hz

theorem chart_dist_dom (x y : ℋ (X 4)) :
    ordinary.Dom (dist (Source.chart z x) (Source.chart z y)) (dist x y) := by
  obtain ⟨C, r⟩ := h.point
  refine ⟨C, ?_⟩
  evt [r, hz]
  simpa using (r.fits hz).lip x y

theorem unchart_dist_dom (x y : ℋ (X 4)) :
    ordinary.Dom (dist (Source.unchart z x) (Source.unchart z y)) (dist x y) := by
  obtain ⟨C, r⟩ := h.point
  refine ⟨C, ?_⟩
  evt [r, hz]
  simpa using (r.fits hz).inv_lip x y

end Rims

end

/-! ## The scale hierarchy

This part of `Rims` holds in every epoch. Schematically:

    1 ≪ rimWidth ≪ 1 / rimPatch ≪ 1 / rimDelta ≪ 1 / rimTail ≪ K

Here each step means the lhs is subpower in the rhs. Positive widths
can be made successively smaller than any power of the preceding
smallness scale, remaining themselves inverse-subpower in K. This
makes it possible to do power-scale analysis in the intermediate
levels (particularly important: the scale of 1 / rimDelta).

These theorems certify the scale fields of `Rims`. Those fields let
users work from a single interface, but one can use the theorems
here if not assuming `Rims`.
-/

public structure RimJump (a b : ℋ ℝ) where
  scale : Scale
  scale_eq [Cur] : scale.val = b⁻¹
  prev : scale.Mag 0 a
  pos : Ev (0 < b)
  cv : Cv b 0
  small (n : ℕ) : Ev (b ≤ a ^ n)
  mag : K.Mag 0 b

-- begin internal

private theorem beyond_mag (f : ℕ → ℋ ℝ) : K.Mag 0 (beyond f).val :=
  ⟨(K.exists_slower f).choose_spec.1, by dominance only [(beyond f).large 1]⟩

private theorem beyond_bd (f : ℕ → ℋ ℝ) (i : ℕ) :
    K.Bd 0 (f i) → (beyond f).Bd 0 (f i) :=
  (K.exists_slower f).choose_spec.2 i

private def jump {a : ℋ ℝ} (p : Ev (0 < a)) (h : Ev (a < 1)) (m : K.Mag 0 a) :
    RimJump a (smaller a) := by
  let L := beyond fun _ => a⁻¹
  have b : L.Bd 0 (a⁻¹) := beyond_bd _ 0 (by dominance only [m])
  have l : K.Mag 0 L.val := beyond_mag _
  change RimJump a (L.val⁻¹)
  exact {
    scale := L
    scale_eq := (inv_inv L.val).symm
    prev := by dominance only [p, h, b]
    pos := Ev.all (inv_pos.mpr L.pos)
    cv := tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop.mpr L.large)
    small := fun n => by dominance only [p, b]
    mag := by dominance only [l]
  }

-- end internal

variable [Epoch]

public theorem rimWidth_large (x : ℝ) : Ev (x ≤ rimWidth) := /-impl-/
  (beyond widthRequest).large x

public theorem rimWidth_mag : K.Mag 0 rimWidth := /-impl-/ beyond_mag _

public theorem rimWidth_slow (i : ℕ) : Ev ((slow i : ℝ) ≤ rimWidth) := /-impl-/ by
  have t : K.Bd 0 (fun [Cur] => (slow i : ℝ)) := by
    simpa using slow_bd (i+1) (fun x => x ⟨i, by omega⟩)
  have b : (beyond widthRequest).Bd 0 (fun [Cur] => (slow i : ℝ)) :=
    beyond_bd _ (i+1) t
  unfold rimWidth; dominance only [b]

public theorem rimWidth_safe (n : ℕ) : Ev (|safety| ^ n ≤ rimWidth) := /-impl-/ by
  have b : (beyond widthRequest).Bd 0 safety := beyond_bd _ 0 safety_bound.1
  unfold rimWidth; dominance only [b]

public def rimPatchJump : RimJump (rimWidth⁻¹) rimPatch := /-impl-/
  jump (.all (inv_pos.mpr rimWidth_pos)) (.all (inv_lt_one_of_one_lt₀ rimWidth_one_lt))
    (by dominance only [rimWidth_mag])

public def rimDeltaJump : RimJump rimPatch rimDelta := /-impl-/
  jump rimPatchJump.pos (.all rimPatch_lt_one) rimPatchJump.mag

public def rimTailJump : RimJump rimDelta rimTail := /-impl-/
  jump rimDeltaJump.pos (.all rimDelta_lt_one) rimDeltaJump.mag

/-- This reduces the construction of `Rims` to the pointwise and derivative estimates. -/
public theorem rims_of_point (h : ∃ C : ℝ, Ev (RimAt C))
    (d : ∀ (w : List (Fin 4)) (x : ℋ (X 4)), K.Bd 0 (pds w radial x)) :
    Rims := /-impl-/
  ⟨rimWidth_large 1, rimWidth_large, rimWidth_slow, rimWidth_safe, rimWidth_mag,
    rimPatchJump.pos, rimPatchJump.cv, rimPatchJump.small, rimPatchJump.mag,
    rimDeltaJump.pos, rimDeltaJump.cv, rimDeltaJump.small, rimDeltaJump.mag,
    rimTailJump.pos, rimTailJump.cv, rimTailJump.small, rimTailJump.mag, h, d⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
