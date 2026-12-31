module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Zone

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Sites: basic data and predicates

This and subsequent files organize geometry and continuation invariants
carried between stages of constructing the hardware (Xa). The two geometries
are treated together, using the two pin types; sector probes continue to
the stop on both branches.

Think of `Heart` as what we can ask of a calibrated host on which to
construct circuitry. `Farm` contains common parameters and does not change
under perturbation or repetition; `Shell` is variable data at one such step.

For modularity we give the predicates some basic fields here and abstract
out the rest in `SiteCore`; we will realize this with concrete clauses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

/-- Environment for calibrated hardware through the placement stages. -/
@[ext] structure Farm where
  zone : Zone
  /-- Access anchor. -/
  anchor : Root
  /-- Central tube radius (I). -/
  rho : ℝ
  /-- Sky wedges (vertex spatial coordinate, direction). -/
  ok : V 3 → V 3 → ℝ
  /-- Locus used in sector exclusions (E); contains pins. -/
  locus : Set (V 3)
  deriving Inhabited

/-- Actual station and auxiliary fake (filled-hole) metric, with period. -/
@[ext] structure Shell where
  p : ℕ
  g : Cyl.Fabric
  f : Cyl.Fabric
  deriving Inhabited

/-- Safety data for working in the presence of holes. Chamber I coordinates. -/
@[ext] structure Safety where
  rails : Finset (V 3)
  patch : Set (V 4)
  tent : Set (V 4)
  deriving Inhabited

namespace Farm
open scoped Ultra

variable (φ : Farm)

abbrev θ := φ.zone.θ
abbrev crease := φ.zone.crease
abbrev pinned := φ.zone.pinned
abbrev K := φ.zone.K

/-- Baseline header regularity. -/
@[upar_def] def j : ℕ := 101 * φ.θ.M

end Farm

namespace Shell

variable (s : Shell) (n m : ℕ) (g' g'' : Cyl.Fabric)

/-- Chamber-time period. -/
abbrev P := Cyl.shift s.p

abbrev i := Cyl.gi s.g
abbrev fi := Cyl.gi s.f
abbrev e := Cyl.ge s.g

/-- Closed carrier of discrepancies in chamber I, used for clearance. -/
def dirty : Set (V 4) := tsupport (s.i - s.fi)

/-- Repeat the period, leaving metric data unchanged. -/
def rep : Shell := { s with p := s.p * n }

/-- Move both metrics by the same increment. -/
def move : Shell := { s with g := g', f := s.f + (g' - s.g) }

@[simp] lemma rep_p : (s.rep n).p = s.p * n := rfl
@[simp] lemma rep_g : (s.rep n).g = s.g := rfl
@[simp] lemma rep_f : (s.rep n).f = s.f := rfl
@[simp] lemma rep_dirty : (s.rep n).dirty = s.dirty := rfl
@[simp] lemma move_p : (s.move g').p = s.p := rfl
@[simp] lemma move_g : (s.move g').g = g' := rfl
@[simp] lemma move_f : (s.move g').f = s.f + (g' - s.g) := rfl

@[simp] lemma rep_one : s.rep 1 = s := by simp [rep]
@[simp] lemma rep_rep : (s.rep n).rep m = s.rep (n * m) := by simp [rep, mul_assoc]
@[simp] lemma move_self : s.move s.g = s := by simp [move]
@[simp] lemma move_move : (s.move g').move g'' = s.move g'' := by
  refine Shell.ext rfl rfl ?_
  rw [move_f, move_f, move_g, move_f]
  abel

@[simp] lemma rep_i : (s.rep n).i = s.i := rfl
@[simp] lemma rep_fi : (s.rep n).fi = s.fi := rfl
@[simp] lemma rep_e : (s.rep n).e = s.e := rfl

lemma rep_P : (s.rep n).P = n * s.P := by
  rw [P, rep_p, Nat.cast_mul, mul_comm, Cyl.shift_mul, Int.cast_natCast]

lemma move_P : (s.move g').P = s.P := rfl
lemma rep_move : (s.rep n).move g' = (s.move g').rep n := rfl

lemma move_diff : (s.move g').g - (s.move g').f = s.g - s.f := by
  rw [move_g, move_f]
  abel

@[simp] lemma move_dirty : (s.move g').dirty = s.dirty := by
  unfold dirty i fi Cyl.gi
  rw [← Cyl.back_sub, move_diff, Cyl.back_sub]

end Shell

/-- Radial request (through stop with margin), pre- or post-laser. -/
def cap (laser : Bool) : ℝ := if laser then 0.195 else 0.196

@[simp] lemma cap_false : cap false = 0.196 := rfl
@[simp] lemma cap_true : cap true = 0.195 := rfl

lemma cap_lo (laser : Bool) : 0.193 < cap laser := by
  cases laser <;> norm_num [cap]

lemma cap_hi (laser : Bool) : cap laser < 0.202 := by
  cases laser <;> norm_num [cap]

section
class SiteCore where
  farm : Farm → Prop
  header : Farm → ℝ → Shell → Prop
  dwells : Farm → ℝ → Shell → Prop
  heart : Farm → ℝ → Shell → Prop

variable [SiteCore]

/-- Parameter validity for a farm (no hypothesis here on its anchor). -/
structure Farm.Valid (φ : Farm) : Prop where
  turf : φ.θ.Valid
  rho_pos : 0 < φ.rho
  rho_lt : φ.rho < 0.001
  farm_extra : SiteCore.farm φ

/-- Header: geometry, through radial level `r`, with no vacuum or access
requirement. Open modulo echo, regularity and confinement of dirt. -/
structure Header (φ : Farm) (r : ℝ) (s : Shell) : Prop where
  farm : φ.Valid
  r_lo : 0.193 ≤ r
  r_hi : r ≤ 0.202
  p_pos : 0 < s.p
  echo : Cyl.Echo s.p s.g
  echo_f : Cyl.Echo s.p s.f
  base : Cyl.Base s.g
  base_f : Cyl.Base s.f
  isCd : Cyl.IsCd φ.j s.g
  isCd_f : Cyl.IsCd φ.j s.f
  clean : s.dirty ⊆ {z | rad (sp z) < φ.rho}
  header_extra : SiteCore.header φ r s

/-- Also a regular vacuum station through the requested level. -/
structure Dwells (φ : Farm) (r : ℝ) (s : Shell) : Prop where
  header : Header φ r s
  dwells_extra : SiteCore.dwells φ r s

/-- Also a rank and access request.
In particular this includes a tangency. -/
structure Heart (φ : Farm) (r : ℝ) (s : Shell) : Prop where
  dwells : Dwells φ r s
  heart_extra : SiteCore.heart φ r s

lemma Header.P_pos {φ : Farm} {r : ℝ} {s : Shell} (h : Header φ r s) : 0 < s.P :=
  Cyl.shift_pos (Int.natCast_pos.mpr h.p_pos)

lemma Heart.header {φ : Farm} {r : ℝ} {s : Shell} (h : Heart φ r s) : Header φ r s :=
  h.dwells.header

end
/-! ## Support of discrepancies -/

open Cyl Filter Topology

namespace Shell

variable {s : Shell} {z : V 4}

lemma isClosed_dirty (s : Shell) : IsClosed s.dirty :=
  isClosed_tsupport _

lemma notMem_dirty : z ∉ s.dirty ↔ s.i =ᶠ[𝓝 z] s.fi := by
  simp only [dirty, notMem_tsupport_iff_eventuallyEq, EventuallyEq, Pi.sub_apply,
    Pi.zero_apply, sub_eq_zero]

lemma eq_at (s : Shell) (z : V 4) : s.i z = s.fi z ↔ s.g (ofI z) = s.f (ofI z) := by
  unfold i fi gi back
  constructor
  · intro h
    have hh := congrArg (fun G => pull G (frame .i z)⁻¹) h
    rw [pull_pull_inv _ (frame_det _ _), pull_pull_inv _ (frame_det _ _)] at hh
    exact EAlg.mat_injective hh
  · intro h
    simp only [place, met, h]

lemma notMem_dirty_physical (hz : z ∈ domI) :
    toI z ∉ s.dirty ↔ s.g =ᶠ[𝓝 z] s.f := by
  rw [notMem_dirty]
  constructor
  · intro h
    filter_upwards [(contDiffAt_toI hz).continuousAt.eventually h, isOpen_domI.mem_nhds hz]
      with x hx hx'
    exact ofI_toI hx' ▸ (eq_at s _).mp hx
  · intro h
    rw [← ofI_toI hz] at h
    filter_upwards [contDiff_ofI.continuous.continuousAt.eventually h] with x hx
    exact (eq_at s _).mpr hx

lemma eq_off (hn : z ∉ s.dirty) : s.g =ᶠ[𝓝 (ofI z)] s.f := by
  rwa [← notMem_dirty_physical (ofI_mem _), toI_ofI]

lemma periodic_dirty (he : Echo s.p s.g) (hf : Echo s.p s.f) :
    Function.Periodic (· ∈ s.dirty) (tx s.P 0) := by
  intro z
  apply propext
  rw [← not_iff_not, notMem_dirty, notMem_dirty]
  have h := (Homeomorph.addRight (tx s.P 0)).map_nhds_eq z
  simp only [Homeomorph.coe_addRight] at h
  simp only [← h, EventuallyEq, eventually_map, P, i, fi, gi, he.back, hf.back]

lemma dirty_empty (h : s.g = s.f) : s.dirty = ∅ := by
  simp [dirty, i, fi, h]

lemma notMem_of_clean {ρ : ℝ} (hc : s.dirty ⊆ {z | rad (sp z) < ρ}) (hz : ρ ≤ rad (sp z)) :
    z ∉ s.dirty :=
  fun h => hz.not_gt (hc h)

end Shell

namespace Header

variable [SiteCore] {φ : Farm} {r : ℝ} {s : Shell} {z : V 4} (hs : Header φ r s)
include hs

lemma periodic_dirty : Function.Periodic (· ∈ s.dirty) (tx s.P 0) :=
  Shell.periodic_dirty hs.echo hs.echo_f

lemma notMem_dirty (hz : φ.rho ≤ rad (sp z)) : z ∉ s.dirty :=
  Shell.notMem_of_clean hs.clean hz

lemma eq_i (hz : φ.rho ≤ rad (sp z)) : s.i =ᶠ[𝓝 z] s.fi :=
  Shell.notMem_dirty.mp (hs.notMem_dirty hz)

lemma eq_ofI (hz : φ.rho ≤ rad (sp z)) : s.g =ᶠ[𝓝 (ofI z)] s.f :=
  Shell.eq_off (hs.notMem_dirty hz)

lemma eq_ofE (hz : φ.rho ≤ rad (sp z)) : s.g =ᶠ[𝓝 (ofE z)] s.f :=
  hs.eq_ofI (by simpa using hz)

end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
