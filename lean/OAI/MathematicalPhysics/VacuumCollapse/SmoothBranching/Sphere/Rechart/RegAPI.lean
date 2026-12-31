module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Gas regularity under neck reparametrization

Xc1.1 continued from `Rechart.Chart`. The spacetime map fixes a neighborhood
of launch and doesn't change Cartesian time anywhere; it respects both slices
and the time orientation. It fixes the cap witness and preserves the gas
region (take outer boundary latitude at `cut 0.206`). We pose here the naturality
of physical brightness and the transfer of the regularity condition
(including all twists). Also Ricci transfer and CSS families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart

set_option autoImplicit false
public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Cyl Render Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable (R : Rechart) {g : Fabric} {α : ℝ} {x : V 4}

theorem map_region (ha : cut 0.205 ≤ α) (hx : x ∈ region α) :
    R.map x ∈ region α := by
  refine ⟨R.map_ne_zero hx.1, lt_of_not_ge fun h => ?_⟩
  have e := R.symm.map_right (ha.trans h)
  rw [R.symm_map_map] at e
  exact hx.2.not_ge (e.symm ▸ h)

theorem witness (ha : cut 0.205 ≤ α) (hw : Witness α g) :
    Witness α (R.fabric g) := by
  obtain ⟨x, r, hr, hx, kw⟩ := hw
  refine ⟨x, r, hr, hx, Coord.noKilling_iff.mpr (fun X hX he =>
    Coord.noKilling_iff.mp kw X hX (fun y hy => ?_))⟩
  have eq : met g =ᶠ[𝓝 y] met (R.fabric g) := by
    filter_upwards [Metric.isOpen_ball.eventually_mem hy] with z hz
    obtain ⟨hne, hl⟩ := hx z (Metric.ball_subset_closedBall hz)
    rw [met, met, R.fabric_right g hne (ha.trans_lt hl)]
  rw [← he hy, Coord.symgrad, Coord.symgrad, Coord.christ_congr eq]

theorem transfer (hg : Good g) (hx : x ≠ 0) :
    Gas.Transfer (met g (R.map x)) (jacmat R.map x) 1 (met (R.fabric g) x) 1 := by
  have hm := hg _ (R.map_ne_zero hx)
  have hn := R.good hg _ hx
  refine ⟨hm, hn, zero_lt_one, by rw [R.met_fabric, one_smul], one_mul _, fun v => ?_⟩
  rw [one_smul, hm.causal_iff, hn.causal_iff, R.jac_map_time hx, R.met_fabric, bil_pull]

section
variable [CurvatureAPI]

theorem ricci (hg : Good g) (hc : IsCd 2 g) (hx : x ≠ 0) :
    Coord.ricci (met (R.fabric g)) x =
      pull (Coord.ricci (met g) (R.map x)) (jacmat R.map x) := by
  have hz := R.map_ne_zero hx
  have hm : Coord.IsMetricAt 2 (met g) (R.map x) :=
    ⟨contDiffAt_met (hc.contDiffAt hz), .of_forall (met_symm g), (hg _ hz).det_ne⟩
  rw [show met (R.fabric g) = Coord.pullback R.map (met g) from funext (R.met_fabric g)]
  exact hm.ricci_pullback ((R.cd_map hx).of_le (by decide)) (R.det_map hx)

theorem bright (hg : Good g) (hc : IsCd 2 g) (hx : x ≠ 0) :
    Coord.ricci (met (R.fabric g)) x ≠ 0 ↔ Coord.ricci (met g) (R.map x) ≠ 0 := by
  rw [R.ricci hg hc hx]
  simpa only [zero_pull] using (pull_eq_iff (g' := 0) (R.det_map hx)).not

open World in
theorem bright_band (hg : Good g) (hc : IsCd 2 g) {a b : ℝ}
    (h : ∀ ⦃u⦄, rad (sp u) ∈ Icc (R.r a) (R.r b) → Coord.ricci (met g) (ofI u) ≠ 0)
    {u} (hu : rad (sp u) ∈ Icc a b) : Coord.ricci (met (R.fabric g)) (ofI u) ≠ 0 := by
  rw [R.bright hg hc (ofI_ne u),
    show ofI u = ofE (switch u) by rw [ofE, switch_switch], R.map_ofE, ofE]
  apply h
  rw [sp_switch, sp_onE, rad_space, sp_switch]
  exact ⟨R.strictMono_r.monotone hu.1, R.strictMono_r.monotone hu.2⟩

end

theorem seedAt_neck {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → Seed} {l k : ℕ} {p : P} {s : P → ℝ}
    (hs : s p ∈ Ioo 0 1) (hd : ContDiffAt ℝ k s p) (hy : SeedAt l k f p) :
    SeedAt l k (fun q => (neck (s q)).seed (f q)) p where
  fst := {
    smooth hx := cd_fabric_neck (a := fun q => (f q).1)
      (WithTop.coe_le_coe.mpr le_top) hx hd hs
      (hy.fst.smooth ((neck _).map_ne_zero hx))
    prop := hy.fst.prop.mono fun q h => ⟨(neck (s q)).fabric_at_zero h.1, (neck _).isCSS h.2⟩
  }
  snd := hy.snd

class RegAPI : Prop where
  /-- Covariance of physical brightness via the induced momentum change. -/
  light_echo (R : Rechart) {g : Fabric} {n : ℕ} {b : Launch}
    (hn : 0 < n) (he : Echo n g) (hc : IsCd 8 g) (hg : Damping.Gentle 8 g)
    (hb : Base (R.fabric g)) (hm : (Gas.phaseGauge 2 1).mem b)
    {x : V 4} (hx : x ≠ 0) (p : V 3) :
    Gas.phys (Gas.light (R.fabric g) b) x p =
      Gas.phys (Gas.light g b) (R.map x)
        (Gas.cross (met (R.fabric g) x) (jacmat R.map x) 1 p)
  /-- Transfer regularity. Both metrics should have the chamber setup (after
  recharting, check temporal slices using `Rechart.base` or `Rechart.base_of`). -/
  gasReg (R : Rechart) {α : ℝ} {n : ℕ} {y : Seed}
    (hy : GasReg α n y) (hb : Base (R.fabric y.1)) (ha : cut 0.205 ≤ α) :
    GasReg α n (R.seed y)

export RegAPI (light_echo gasReg)

theorem eight_le_core : 8 ≤ coreLevel := by rw [coreLevel_eq, baseLevel_eq]; decide

theorem phase_sq {b : Launch} (h : (Gas.phaseGauge 1 8).mem b) :
    (Gas.phaseGauge 2 1).mem (b ^ 2) := by
  obtain ⟨r, hr⟩ := h
  have hc := Gas.PhaseBall.of_le hr (show 1 ≤ 8 by decide)
  rw [pow_two]
  exact ⟨_, hc.mul hc⟩

theorem light [RegAPI] {n : ℕ} {y : Seed}
    (hy : GasReg α n y) (hb : Base (R.fabric y.1))
    (hx : x ≠ 0) (p : V 3) :
    Gas.phys (Gas.light (R.fabric y.1) (y.2 ^ 2)) x p =
      Gas.phys (Gas.light y.1 (y.2 ^ 2)) (R.map x)
        (Gas.cross (met (R.fabric y.1) x) (jacmat R.map x) 1 p) := by
  obtain ⟨r, hr⟩ := hy.mem
  exact R.light_echo hy.hp hy.echo (hy.cd.of_le (by exact_mod_cast eight_le_core))
    ((hy.gentle rfl).of_le (eight_le_core.trans (le_gasBudget _))) hb
    (phase_sq ⟨r, Gas.PhaseBall.of_le hr.2.2 eight_le_core⟩) hx p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rechart
