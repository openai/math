module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Sites: basic data and predicates

This and subsequent files organize geometry and continuation invariants
carried between stages of constructing the hardware. In IV we work
symmetrically under reversal; both chambers have sectors with a cap
and full inter-chamber flights through them in either direction.

Think of `Heart` as what we can ask of a calibrated host on which to
construct circuitry. `Farm` contains common parameters and does not change
under perturbation or repetition; `Shell` is variable data at one such step.

For modularity we give the predicates some basic fields here and abstract
out the rest in `SiteCore`; we will realize this with concrete clauses.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set

/-- Environment for calibrated hardware through the placement stages. -/
@[ext] structure Farm where
  θ : Turf
  /-- Central tube radius (in either shrinking chamber). -/
  rho : ℝ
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
open scoped SmoothBranching.Ultra

variable (φ : Farm)

/- Sectors are unrestricted; no exclusions. -/

def ok (_ : Farm) (_ _ : V 3) : ℝ := 1
def locus (_ : Farm) : Set (V 3) := ∅

/-- Baseline header regularity. -/
@[upar_def] def j : ℕ := 101 * φ.θ.M

end Farm

namespace Shell

variable (s : Shell) (n m : ℕ) (g' g'' : Cyl.Fabric)

/-- Chamber-time period. -/
abbrev P := Cyl.shift s.p

abbrev i := Cyl.gi s.g
abbrev fi := Cyl.gi s.f

def rev : Shell := ⟨s.p, PRS.face true s.g, PRS.face true s.f⟩

/-- Closed carrier of discrepancies in chamber I, used for clearance. -/
def dirty : Set (V 4) := {z | rad (sp z) ≤ 0.211} ∩ tsupport (s.i - s.fi)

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

@[simp] lemma rev_p : s.rev.p = s.p := rfl
@[simp] lemma rev_g : s.rev.g = PRS.face true s.g := rfl
@[simp] lemma rev_f : s.rev.f = PRS.face true s.f := rfl
@[simp] lemma rev_P : s.rev.P = s.P := rfl
@[simp] lemma rep_rev : (s.rep n).rev = s.rev.rep n := rfl

@[simp] lemma rev_rev : s.rev.rev = s := by simp [rev]

lemma move_rev : (s.move g').rev = s.rev.move (PRS.face true g') := by
  simp [move, rev, PRS.face_add, PRS.face_sub]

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
  header : Farm → ℝ → Shell → Prop
  dwells : Farm → ℝ → Shell → Prop

/-- Parameter validity for a farm. -/
structure Farm.Valid [SiteCore] (φ : Farm) : Prop where
  turf : φ.θ.Valid
  rho_pos : 0 < φ.rho
  rho_tiny : φ.rho < 1e-60

variable [SiteCore]

lemma Farm.Valid.velocity {φ : Farm} (h : φ.Valid) : φ.rho ≤ 1e-50 :=
  h.rho_tiny.le.trans (by norm_num)

lemma Farm.Valid.rho_lt {φ : Farm} (h : φ.Valid) : φ.rho < 0.001 :=
  h.velocity.trans_lt (by norm_num)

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
  clean_rev : s.rev.dirty ⊆ {z | rad (sp z) < φ.rho}
  header_extra : SiteCore.header φ r s

/-- Also a regular vacuum station through the requested level. -/
structure Dwells (φ : Farm) (r : ℝ) (s : Shell) : Prop where
  header : Header φ r s
  dwells_extra : SiteCore.dwells φ r s

abbrev Heart := Dwells

lemma Dwells.dwells {φ : Farm} {r : ℝ} {s : Shell} (h : Dwells φ r s) : Dwells φ r s := h

lemma Header.P_pos {φ : Farm} {r : ℝ} {s : Shell} (h : Header φ r s) : 0 < s.P :=
  Cyl.shift_pos (Int.natCast_pos.mpr h.p_pos)

end
/-! ## Support of discrepancies -/

open SmoothBranching.Cyl Filter Topology

namespace Shell

variable {s : Shell} {z : V 4}

lemma isClosed_dirty (s : Shell) : IsClosed s.dirty :=
  (isClosed_le (continuous_rad.comp continuous_sp) continuous_const).inter (isClosed_tsupport _)

lemma notMem_dirty_imp : z ∉ s.dirty ↔ (rad (sp z) ≤ 0.211 → s.i =ᶠ[𝓝 z] s.fi) := by
  simp only [dirty, mem_inter_iff, mem_ofPred, not_and, notMem_tsupport_iff_eventuallyEq,
    EventuallyEq, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]

lemma notMem_dirty (hr : rad (sp z) ≤ 0.211) : z ∉ s.dirty ↔ s.i =ᶠ[𝓝 z] s.fi := by
  rw [notMem_dirty_imp, imp_iff_right hr]

lemma eq_at (s : Shell) (z : V 4) : s.i z = s.fi z ↔ s.g (ofI z) = s.f (ofI z) := by
  unfold i fi gi back
  constructor
  · intro h
    have hh := congrArg (fun G => pull G (frame .i z)⁻¹) h
    rw [pull_pull_inv _ (frame_det _ _), pull_pull_inv _ (frame_det _ _)] at hh
    exact EAlg.mat_injective hh
  · intro h
    simp only [place, met, h]

lemma notMem_dirty_physical (hz : z ∈ domI) (hr : rad (sp (toI z)) ≤ 0.211) :
    toI z ∉ s.dirty ↔ s.g =ᶠ[𝓝 z] s.f := by
  rw [notMem_dirty hr]
  constructor
  · intro h
    filter_upwards [(contDiffAt_toI hz).continuousAt.eventually h, isOpen_domI.mem_nhds hz]
      with x hx hx'
    exact ofI_toI hx' ▸ (eq_at s _).mp hx
  · intro h
    rw [← ofI_toI hz] at h
    filter_upwards [contDiff_ofI.continuous.continuousAt.eventually h] with x hx
    exact (eq_at s _).mpr hx

lemma eq_off (hr : rad (sp z) ≤ 0.211) (hn : z ∉ s.dirty) : s.g =ᶠ[𝓝 (ofI z)] s.f := by
  rwa [← notMem_dirty_physical (ofI_mem _) (by rwa [toI_ofI]), toI_ofI]

lemma periodic_dirty (he : Echo s.p s.g) (hf : Echo s.p s.f) :
    Function.Periodic (· ∈ s.dirty) (tx s.P 0) := by
  intro z
  apply propext
  rw [← not_iff_not, notMem_dirty_imp, notMem_dirty_imp, sp_add, sp_tx, add_zero]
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

lemma eq_i (hz : φ.rho ≤ rad (sp z)) (hr : rad (sp z) ≤ 0.211) :
    s.i =ᶠ[𝓝 z] s.fi :=
  (Shell.notMem_dirty hr).mp (hs.notMem_dirty hz)

lemma eq_ofI (hz : φ.rho ≤ rad (sp z)) (hr : rad (sp z) ≤ 0.211) :
    s.g =ᶠ[𝓝 (ofI z)] s.f :=
  Shell.eq_off hr (hs.notMem_dirty hz)

lemma eq_ofE (hz : φ.rho ≤ rad (sp z)) (hr : rad (sp z) ≤ 0.211) :
    s.g =ᶠ[𝓝 (ofE z)] s.f :=
  hs.eq_ofI (by simpa using hz) (by simpa using hr)

end Header

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
