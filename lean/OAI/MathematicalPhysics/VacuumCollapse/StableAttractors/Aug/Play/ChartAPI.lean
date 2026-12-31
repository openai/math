module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Global charts of augmented plays

For a solution the pose in the slots is valid and periodic.
This gives a *global* chart `p.phi` (aligned → lab), with inverse `p.psi`.
It preserves time and respects the echoes. In particular
`p.domain`, the image of `p.D`, has membership characterized via `p.psi`.

Convenient stand-alone hypothesis `p.Charts` so we can work with this geometry
even without a solution; for `p.Solves`, use `Solves.charts`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER

variable {c : Source.Config} {p : Play c} {k : ℕ∞}

/-- Valid periodic pose at regularity k. -/
structure Charts (p : Play c) (k : ℕ∞) : Prop where
  pose_valid : ∀ t, (p.pose t).Valid
  pose_reg : ∀ t, CAt k p.pose t
  pose_per : Function.Periodic p.pose p.L

lemma Solves.charts (h : p.Solves) : p.Charts (mid c) := /-impl-/ by
  exact ⟨fun t => h.sol.ok.pose t trivial,
         fun t => (h.reg.slots t trivial).fst.fst,
         fun _ => congrArg Source.Slots.pose (h.periodic.slots _)⟩

@[simp] lemma phi_time (p : Play c) (x : X 4) : p.phi x 0 = x 0 := /-impl-/ Source.chart_time _ _

@[simp] lemma psi_time (p : Play c) (x : X 4) : p.psi x 0 = x 0 := /-impl-/ Source.unchart_time _ _

@[simp] lemma ray_time (p : Play c) (t : ℝ) : p.ray t 0 = t := /-impl-/ by simp [ray]

namespace Charts
variable (h : p.Charts k) {x : X 4}
include h

lemma psi_phi (x) : p.psi (p.phi x) = x := /-impl-/ Source.unchart_chart (h.pose_valid _)

lemma phi_psi (x) : p.phi (p.psi x) = x := /-impl-/ Source.chart_unchart (h.pose_valid _)

lemma lower {j : ℕ∞} (hl : j ≤ k) : p.Charts j := /-impl-/
  { h with pose_reg := fun t => (h.pose_reg t).lower hl }

lemma phi_reg (x) : CAt k p.phi x := /-impl-/ Source.chart_reg (h.pose_reg _) (h.pose_valid _)

lemma psi_reg (x) : CAt k p.psi x := /-impl-/ Source.unchart_reg (h.pose_reg _) (h.pose_valid _)

lemma ray_reg (t) : CAt k p.ray t := /-impl-/
  (h.phi_reg _).comp (f := fun u => X.cons u focus) t
    ((X.contDiff_cons.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)

/-- Global alignment chart (here as a homeomorphism; see `phi_reg`, `psi_reg`
for regularity and `phi_det`, `psi_det` for orientation). -/
@[expose] def homeo : X 4 ≃ₜ X 4 where
  toFun := p.phi
  invFun := p.psi
  left_inv := h.psi_phi
  right_inv := h.phi_psi
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ => (h.phi_reg _).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (h.psi_reg _).continuousAt

lemma phi_det (hk : 1 ≤ k) (x) : 0 < (jac p.phi x).det := /-impl-/
  Source.chart_det ((h.lower hk).pose_reg _) (h.pose_valid _)

lemma psi_det (hk : 1 ≤ k) (x) : 0 < (jac p.psi x).det := /-impl-/
  Source.unchart_det ((h.lower hk).pose_reg _) (h.pose_valid _)

lemma phi_far (hx : 0.04 ≤ ‖X.tail x - focus‖) : p.phi x = x := /-impl-/
  Source.chart_support (h.pose_valid _) hx

lemma psi_far (hx : 0.04 ≤ ‖X.tail x - focus‖) : p.psi x = x := /-impl-/
  Source.unchart_support (h.pose_valid _) hx

omit h in
lemma far (hx : 0.33 ≤ rad x) : 0.04 ≤ ‖X.tail x - focus‖ := /-impl-/ (focus_far hx).le

lemma phi_fixed (hx : 0.33 ≤ rad x) : p.phi x = x := /-impl-/ h.phi_far (far hx)

lemma psi_fixed (hx : 0.33 ≤ rad x) : p.psi x = x := /-impl-/ h.psi_far (far hx)

lemma phi_tube {R : ℝ} (hl : 0.33 ≤ R) : p.phi x ∈ tube R ↔ x ∈ tube R := /-impl-/
  Source.chart_mem_tube (h.pose_valid _) hl

lemma psi_tube {R : ℝ} (hl : 0.33 ≤ R) : p.psi x ∈ tube R ↔ x ∈ tube R := /-impl-/ by
  rw [← h.phi_tube hl, h.phi_psi]

lemma mem_domain : x ∈ p.domain ↔ p.psi x ∈ p.D := /-impl-/ by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [h.psi_phi]
  · exact fun hx => ⟨_, hx, h.phi_psi _⟩

lemma domain_subset (hv : p.Valid) : p.domain ⊆ tube 1 := /-impl-/
  fun _ hx => (h.psi_tube (by norm_num)).mp (hv.small (h.mem_domain.mp hx))

lemma domain_closed (hv : p.Valid) : IsClosed p.domain := /-impl-/
  h.homeo.isClosedMap _ hv.closed

omit h in
lemma lab (I : Set ℝ) : x ∈ p.lab I ↔ x ∈ p.domain ∧ x 0 ∈ I := /-impl-/ by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨_, hy.1, rfl⟩, hy.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, ht⟩
    exact ⟨_, ⟨hy, ht⟩, rfl⟩

lemma phi_shift (n : ℤ) (x) :
    p.phi (x + X.cons (n*p.L) 0) = p.phi x + X.cons (n*p.L) 0 := /-impl-/ by
  have per : Function.Periodic p.pose (n*p.L) := by
    simpa using h.pose_per.zsmul n
  simp only [phi, Source.chart, Pi.add_apply, X.cons_zero, X.tail_add,
    X.tail_cons, add_zero, per (x 0)]
  rw [← X.cons_add, add_zero]

lemma psi_shift (n : ℤ) (x) :
    p.psi (x + X.cons (n*p.L) 0) = p.psi x + X.cons (n*p.L) 0 := /-impl-/ by
  apply h.homeo.injective
  change p.phi _ = p.phi _
  rw [h.phi_shift, h.phi_psi, h.phi_psi]

lemma ray_shift (n : ℤ) (t) :
    p.ray (t + n*p.L) = p.ray t + X.cons (n*p.L) 0 := /-impl-/ by
  unfold ray
  rw [← h.phi_shift, ← X.cons_add, add_zero]

lemma phi_shift_one (x) :
    p.phi (x + X.cons p.L 0) = p.phi x + X.cons p.L 0 := /-impl-/ by
  simpa only [Int.cast_one, one_mul] using h.phi_shift 1 x

lemma psi_shift_one (x) :
    p.psi (x + X.cons p.L 0) = p.psi x + X.cons p.L 0 := /-impl-/ by
  simpa only [Int.cast_one, one_mul] using h.psi_shift 1 x

lemma ray_shift_one (t) :
    p.ray (t + p.L) = p.ray t + X.cons p.L 0 := /-impl-/ by
  simpa only [Int.cast_one, one_mul] using h.ray_shift 1 t

lemma domain_shift (hv : p.Valid) (n : ℤ) :
    x + X.cons (n*p.L) 0 ∈ p.domain ↔ x ∈ p.domain := /-impl-/ by
  have per : Function.Periodic p.slice (n*p.L) := by simpa using hv.echo.zsmul n
  rw [h.mem_domain, h.mem_domain, h.psi_shift, ← X.cons_tail (p.psi x), ← X.cons_add, add_zero]
  exact Set.ext_iff.mp (per _) _

end Charts

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
