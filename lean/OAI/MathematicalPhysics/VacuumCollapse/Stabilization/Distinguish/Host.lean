module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.DeviceWorks
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.HeaderAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Porch
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.PrismWard
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish

open Stabilization

/-!
# East geometry of a host

Two ingredients used with spectral stations:

* In expanding coordinates a full station yields a physical vacuum
  metric; the corresponding reduced field hence has zero vacuum
  residual in an agreement window.
* Transfer a ward (absence of Killing fields) to the open exterior
  by exhibiting a suitable smaller witness inside it.
-/

set_option autoImplicit false

public section
noncomputable section

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching
open Set Filter Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "M" => V 4
local notation "G" => Ten ℝ

open SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Regauge Stabilization.Branching.Cal

private lemma scale_host (s : Shell) :
    (fun z => Real.exp (2 * z 0) • s.e z) =
      Coord.pullback (Cyl.place .f) (Cyl.met s.g) := by
  funext z
  rw [← Cyl.exp_back]
  change _ = Real.exp (2 * (1 * z 0)) • s.e z
  rw [one_mul]

private lemma cd_place (z : M) : ContDiffAt ℝ 3 (Cyl.place .f) z :=
  (Cyl.contDiff_place .f).contDiffAt.of_le (by decide)

section
variable [SiteCore] {φ : Farm} {r : ℝ} {s : Shell}

private lemma metric_cart (h : Header φ r s) (z : M) :
    Coord.IsMetricAt 2 (Cyl.met s.g) (Cyl.place .f z) :=
  let ne := Cyl.place_ne .f z
  ⟨(h.cd_met ne).of_le h.farm.porch_two, .of_forall fun _ => Cyl.met_symm ..,
    (h.base.good _ ne).det_ne⟩

private lemma metric (h : Header φ r s) (z : M) :
    Coord.IsMetricAt 2 (fun x => Real.exp (2 * x 0) • s.e x) z := by
  rw [scale_host]
  exact (metric_cart h z).pullback (cd_place z) (Cyl.jac_place_det _ _)

lemma hostVac [SiteBridge] [GeometryAPI] [CurvatureAPI]
    (h : Dwells φ r s) (z) :
    Coord.IsMetricAt 2 (fun x => Real.exp (2 * x 0) • s.e x) z ∧
      Coord.ricci (fun x => Real.exp (2 * x 0) • s.e x) z = 0 := by
  refine ⟨metric h.header z, ?_⟩
  rw [scale_host]
  have ne := Cyl.place_ne .f z
  have hv := h.reg.ricci ⟨ne, Render.lat_lt_full (Cyl.cutAll_pos _) ne⟩
  rw [(metric_cart h.header z).ricci_pullback (cd_place z) (Cyl.jac_place_det _ _),
    Coord.pullback, hv, zero_pull]

end

open Stabilization.IsoChamber

lemma vac_core [GeometryAPI] {g : Bichar.Met} {q : Ground G}
    (h : ∀ z ∈ eastWindow, Coord.ricci (fun z => Real.exp (2 * z 0) • g z) z = 0)
    (hc : q.Class 3 univ) (good : ∀ z, Reduced.Good (q.uncurry z))
    (eq : EqOn (met q) g eastWindow) :
    ∀ z, sp z ∈ ke 0.196 → weft .e q z = 0 := by
  let r := rflip 0.123
  have room {x : M} : x ∈ eastWindow ↔ x ∈ cylinder r :=
    le_radF_iff (by norm_num) (by norm_num)
  have vac : EqOn (weft .e q) 0 (inside r) := by
    intro z hz
    have hw := room.mpr (inside_sub hz)
    have e : physical q =ᶠ[𝓝 z] fun x => Real.exp (2 * x 0) • g x :=
      (isOpen_inside.eventually_mem hz).mono fun _ hx =>
        congrArg (_ • ·) (eq (room.mpr (inside_sub hx)))
    exact (weft_ricci ((hc.at trivial).of_le (by decide)) (good z)).mpr
      ((Coord.ricci_congr e).trans (h z hw))
  have c : Continuous (weft .e q) :=
    continuous_iff_continuousAt.mpr fun z =>
      (weft_cd (n := 1) .e (hc.at trivial) (good z)).continuousAt
  intro z hz
  exact vac.closure c continuous_zero
    (dense_inside (rflip_pos (by norm_num)) (room.mp hz.1))

/-! ### Ward against chamber symmetries -/

private def D := {z : M | 0.130 < radF (sp z)}

private lemma domain : D = inside (rflip 0.130) :=
  Set.ext fun _ => lt_radF_iff (by norm_num) (by norm_num)

lemma headerProof [SiteCore] [HeaderWorld] [Coord.KillingAPI] : HeaderAPI where
  noKilling {φ r s u} h e := by
    have op : IsOpen D := domain.symm ▸ isOpen_inside
    have eq : EqOn (physical u)
        (Coord.pullback (Cyl.place .f) (Cyl.met s.g)) D := by
      rw [← scale_host]
      intro z hz
      exact congrArg (_ • ·) (e z ⟨(by norm_num : (0.123 : ℝ) ≤ 0.130).trans
        (le_of_lt hz), (radF_lt _).le.trans (by norm_num)⟩).symm
    have m (z) (hz : z ∈ D) : Coord.IsMetricAt 2 (physical u) z := by
      rw [← scale_host] at eq
      exact (metric h z).congr (eq.eventuallyEq_of_mem (op.mem_nhds hz))
    refine (PrismWard.no_symmetry h.prism (Or.inr rfl) op
      (by rw [domain]; exact convex_inside.isPreconnected) m eq.symm
      (show (0 : ℝ) + 0.1 ≤ 1 by norm_num) ?_).noKilling
    rw [domain]
    intro z hz _
    rw [abs_lt, sub_lt_iff_lt_add] at hz
    exact hz.2.trans (by norm_num [rflip])

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Distinguish.headerProof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish
