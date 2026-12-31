module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Portal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Chamber temporal criterion and transition calculus

Including rotations (for the paired spherical construction), transition to the
expanding disk in the other time direction, and reversal of the oriented
cones on changing sides.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open Cyl _root_.Set Real
open scoped Topology _root_.ContDiff

open _root_.Filter World
open scoped _root_.Matrix Matrix.Norms.Elementwise

section Rotations
open Sphere

private theorem spins (g : SO) (u : V 4) :
    ofI (SO.spin g *ᵥ u) = SO.spin g *ᵥ ofI u := by
  rw [← tx_sp u, SO.spin_mulVec_tx]
  by_cases h : sp u = 0
  · simp [h, SO.spin_mulVec_tx]
  · have h' : (g.1 *ᵥ sp u) ≠ 0 :=
      rad_pos_iff.mp (by rw [SO.rad_mulVec]; exact rad_pos_iff.mpr h)
    rw [ofI_tx _ h', ofI_tx _ h, Matrix.mulVec_smul, SO.spin_mulVec_tx, rI, SO.rad_mulVec]
    rfl

theorem turn_spin (b : Bool) (g : SO) (p : V 4) :
    turn b (SO.spin g *ᵥ p) = SO.spin g *ᵥ turn b p := by
  cases b
  · rfl
  simp only [turn, Mirror.rev, SO.spin_mulVec_tx, Matrix.mulVec_smul]
  by_cases h : sp p = 0
  · simp [SO.spin_mulVec, h]
  · rw [← ofI_toI (Or.inl h), ← spins, toI_ofI, toI_ofI, spins]
    simp only [SO.spin_mulVec, tx_zero, sp_tx, rI, SO.rad_mulVec]

theorem into_spin (b : Bool) (g : SO) (u : V 4) :
    into b (SO.spin g *ᵥ u) = SO.spin g *ᵥ into b u := by
  rw [into, spins, turn_spin]; rfl

theorem port_spin {b : Bool} {p : V 4} (hp : p ∈ port b) (g : SO) :
    SO.spin g *ᵥ p ∈ port b := by
  rw [← into_outof hp, ← into_spin]
  exact into_mem ..

theorem outof_spin {b : Bool} {p : V 4} (hp : p ∈ port b) (g : SO) :
    outof b (SO.spin g *ᵥ p) = SO.spin g *ᵥ outof b p := by
  rw [← into_outof hp, ← into_spin, outof_into, outof_into]

end Rotations

namespace Mirror

/-- Spatial coordinate from the future disk to its version in the second face's
shrinking coordinates. This is a diffeomorphism of spatial coordinates; on
the region of interest just reverse time for the time coordinate. -/
def fromD (w : V 3) : V 3 := sp (outof true (ofD (tx 0 w)))

def unD (x : V 3) : V 3 := sp (toD (into true (tx 0 x)))

def fromD4 (y : V 4) := tx (-y 0) (fromD (sp y))

private theorem here (u : V 4) : ofD u ∈ port true :=
  port_true ▸ ofD_mem u

private theorem there (u : V 4) : into true u ∈ domD :=
  port_true ▸ into_mem true u

theorem sp_out_D (u : V 4) : sp (outof true (ofD u)) = fromD (sp u) := by
  have e : u = tx (0 + u 0) (sp u) := by rw [zero_add, tx_sp]
  conv_lhs => rw [e]
  rw [ofD_shift, outof_exp_smul (here _), sp_sub, sp_tx, sub_zero]
  rfl

theorem sp_in_D (u : V 4) : sp (toD (into true u)) = unD (sp u) := by
  have e : u = tx 0 (sp u) + tx (u 0) 0 := by rw [← tx_add, zero_add, add_zero, tx_sp]
  conv_lhs => rw [e]
  rw [into_shift, toD_exp_smul (there _), sp_tx]
  rfl

theorem unD_fromD (w : V 3) : unD (fromD w) = w := by
  rw [fromD, ← sp_in_D, into_outof (here _), toD_ofD, sp_tx]

theorem fromD_unD (x : V 3) : fromD (unD x) = x := by
  rw [unD, ← sp_out_D, ofD_toD (there _), outof_into, sp_tx]

theorem cd_fromD : ContDiff ℝ ∞ fromD := by
  have h : ContDiff ℝ ∞ (outof true ∘ ofD) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      (contDiffAt_outof (here u)).comp u contDiff_ofD.contDiffAt
  exact contDiff_sp.comp (h.comp (contDiff_const.tx contDiff_id))

theorem cd_unD : ContDiff ℝ ∞ unD := by
  have h : ContDiff ℝ ∞ (toD ∘ into true) :=
    contDiff_iff_contDiffAt.mpr fun u =>
      (contDiffAt_toD (there u)).comp u (contDiff_into true).contDiffAt
  exact contDiff_sp.comp (h.comp (contDiff_const.tx contDiff_id))

theorem cd_fromD4 : ContDiff ℝ ∞ fromD4 :=
  (contDiff_apply ℝ ℝ 0).neg.tx (cd_fromD.comp contDiff_sp)

private theorem out_axis (t : ℝ) :
    outof true (ofD (tx t 0)) = tx (-t) 0 := by
  have e := into_axis true (-t)
  simp at e
  rw [ofD_axis, ← e, outof_into]

theorem fromD_zero : fromD 0 = 0 := by rw [fromD, out_axis, sp_tx]

variable {w : V 3}

private theorem out_across (hw : w ≠ 0) (t : ℝ) :
    outof true (ofD (tx t w)) = across (tx (rD w - t) (ofDisk w)) := by
  rw [ofD_eq_ofI _ hw]
  exact outof_into_other false (by simpa [ofDisk_eq_zero] using hw)

theorem rad_fromD (hw : w ≠ 0) :
    rad (fromD w) = dual (rad (ofDisk w)) := by
  rw [fromD, out_across hw, rad_across (by simpa [ofDisk_eq_zero] using hw), sp_tx]

theorem core_fromD (hw : rad w ≤ diskRadius 0.115) :
    rad (fromD w) ≤ 0.138 := by
  by_cases h : w = 0
  · rw [h, fromD_zero, rad_zero]; norm_num
  have hl : (0:ℝ) < 0.115 := by norm_num
  have e := (le_ofDisk h hl).mpr hw
  rw [rad_fromD h]
  refine (dual_anti.antitoneOn hl (hl.trans_le e) e).trans ?_
  rw [dual_collar (by constructor <;> norm_num)]; norm_num

theorem fromD4_into {u : V 4} (h : rad (sp u) ≤ diskRadius 0.110) :
    into true (fromD4 u) = ofD u := by
  suffices e : fromD4 u = outof true (ofD u) from e ▸ into_outof (here _)
  rw [fromD4, ← sp_out_D]
  suffices e : outof true (ofD u) 0 = -u 0 by rw [← e, tx_sp]
  conv_lhs => rw [← tx_sp u]
  by_cases hz : sp u = 0
  · rw [hz, out_axis, tx_zero]
  · rw [out_across hz, across_zero (by rw [sp_tx]; exact (le_ofDisk hz (by norm_num)).mpr h),
        tx_zero, sp_tx, rI_ofDisk hz]; ring

theorem pull_fromD4 (g : Fabric) {u : V 4} (h : rad (sp u) < diskRadius 0.110) :
    gd g u = pull (gi (face true g) (fromD4 u)) (jacmat fromD4 u) := by
  have he : (into true ∘ fromD4) =ᶠ[𝓝 u] ofD := by
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually_lt
        continuousAt_const h] with v hv
    exact fromD4_into hv.le
  apply smul_right_injective _ (exp_pos (2*scaleLog .d u)).ne'
  have e : 2 * scaleLog .d u = -2 * fromD4 u 0 := by simp [fromD4, scaleLog]
  dsimp only
  rw [gd, exp_back, Coord.pullback, place, ← he.jacmat_eq, ← fromD4_into h.le,
      jacmat_comp (diff_into ..) (cd_fromD4.differentiable (by simp) u),
      pull_mul, pull_into, e, smul_pull]

theorem near_pull_fromD4 (g : Fabric) {u : V 4} (h : rad (sp u) ≤ diskRadius 0.115) :
    gd g =ᶠ[𝓝 u] (fun y => pull (gi (face true g) (fromD4 y)) (jacmat fromD4 y)) := by
  have h' : rad (sp u) < diskRadius 0.110 :=
    h.trans_lt (diskRadius_strictAntiOn (by norm_num) (by norm_num) (by norm_num))
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually_lt
      continuousAt_const h'] with v hv
  exact pull_fromD4 g hv

end Mirror

/-! ## Reversing transitions -/

variable {b : Bool} {p u : V 4} {g : Fabric}

theorem jac_turn_time (hp : p ∈ X) (v : V 4) :
    (jacmat (turn true) p *ᵥ v) 0 = -v 0 := by
  let L : V 4 →L[ℝ] ℝ := .proj 0
  have h := fderiv_apply (diff_turn true hp) 0
  rw [show (fun x => turn true x 0) = ⇑(-L) from funext (turn_time true),
      (-L).fderiv] at h
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun h.symm v

private theorem sliced_more (hp : p ∈ X) (h : Sliced (met g (turn b p))) :
    Sliced (met (face b g) p) := by
  cases b
  · exact h
  · rw [met_face _ _ hp]
    exact h.pull_of_zero (jac_turn_det _ hp) (fun v hv => by rw [jac_turn_time hp, hv, neg_zero])

theorem sliced_face (b : Bool) (g : Fabric) (hp : p ∈ X) :
    Sliced (met (face b g) p) ↔ Sliced (met g (turn b p)) := by
  refine ⟨fun h => ?_, sliced_more hp⟩
  rw [← face_face b g]
  exact sliced_more (turn_mem.mpr hp) (by rwa [turn_turn])

theorem slice_turn (g : Fabric) (hp : p ∈ X) :
    Cone.ofSlice (met (face true g) p) =
    ((Cone.ofSlice (met g (turn true p))).reverse.pull (jacmat (turn true) p)) := by
  rw [met_face _ _ hp]
  refine Cone.eq rfl (fun v => ?_)
  rw [Cone.pull_time, Cone.reverse_time, Cone.ofSlice_time, Cone.ofSlice_time, bil_pull,
      bil_neg_left, bil_neg_right, neg_neg, Pi.neg_apply, jac_turn_time hp, neg_neg]

theorem face_not (b : Bool) (g : Fabric) :
    face (!b) g = face true (face b g) := by
  cases b <;> simp

theorem ori_false (g : Fabric) (u : V 4) :
    ori .i (face false g) u =
      ((Cone.ofSlice (met g (into false u))).pull (jacmat (into false) u)).scale
        (exp (2 * u 0)) := by
  rw [ori_eq, show -(2 * scaleLog .i u) = 2 * u 0 by simp [scaleLog]]
  rfl

theorem ori_true (g : Fabric) (u : V 4) :
    ori .i (face true g) u =
      ((Cone.ofSlice (met g (into true u))).reverse.pull (jacmat (into true) u)).scale
        (exp (2 * u 0)) := by
  rw [ori_eq, show -(2 * scaleLog .i u) = 2 * u 0 by simp [scaleLog],
    slice_turn g (place_ne .i u), jac_into, Cone.pull_mul]
  rfl

theorem jac_into_not (b : Bool) (h : sp u ≠ 0) :
    jacmat (into b) u = jacmat (into (!b)) (across u) * jacmat across u := by
  have he : into b =ᶠ[𝓝 u] (into (!b) ∘ across) := by
    filter_upwards [continuous_sp.continuousAt.eventually_ne h] with v hv
    exact (into_other _ hv).symm
  rw [he.jacmat_eq]
  exact jacmat_comp (diff_into ..) ((contDiffAt_across h).differentiableAt (by simp))

theorem jac_across_det (h : sp u ≠ 0) : (jacmat across u).det ≠ 0 := by
  have h0 := jac_into_det false u
  rw [jac_into_not _ h, Matrix.det_mul] at h0
  exact (mul_ne_zero_iff.mp h0).2

private theorem ori_aux (g : Fabric) (h : sp u ≠ 0) :
    ori .i (face true g) u =
      ((ori .i (face false g) (across u)).reverse.pull (jacmat across u)).scale
        (exp (2 * (u 0 - across u 0))) := by
  rw [ori_true, ori_false, ← into_other _ h, jac_into_not _ h, Cone.pull_mul,
      ← Cone.scale_reverse, ← Cone.pull_reverse, Cone.pull_scale, Cone.scale_scale,
      ← exp_add, show 2 * (u 0 - _) + 2 * across u 0 = 2 * u 0 by ring]
  rfl

theorem ori_across (b : Bool) (g : Fabric) (h : sp u ≠ 0) :
    ori .i (face b g) u =
      ((ori .i (face (!b) g) (across u)).reverse.pull (jacmat across u)).scale
        (exp (2 * (u 0 - across u 0))) := by
  have e := ori_aux (face (!b) g) h
  rwa [← face_not, Bool.not_not, face_false] at e

theorem gi_across (b : Bool) (g : Fabric) (h : sp u ≠ 0) :
    gi (face b g) u =
      exp (2 * (u 0 - across u 0)) •
        pull (gi (face (!b) g) (across u)) (jacmat across u) :=
  congrArg Cone.g (ori_across b g h)

theorem rising_reverse (C : Cone 4) (u : V 4) (f : V 4 → ℝ) :
    Rising C.reverse u (-f) ↔ Rising C u f := by
  rw [Rising, Rising, fderiv_neg]
  simp only [Cone.reverse_causal, neg_apply]
  constructor
  · intro h v hv hn
    simpa using h (-v) (by rwa [neg_neg]) (neg_ne_zero.mpr hn)
  · intro h v hv hn
    simpa using h (-v) hv (neg_ne_zero.mpr hn)

theorem rising_across (b : Bool) (g : Fabric) (h : sp u ≠ 0)
    {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f (across u)) :
    Rising (ori .i (face b g) u) u ((-f) ∘ across) ↔
      Rising (ori .i (face (!b) g) (across u)) (across u) f := by
  rw [ori_across _ _ h, rising_pull
      ((contDiffAt_across h).differentiableAt (by simp))
      (jac_across_det h) hf.neg (exp_pos _), rising_reverse]

open Mirror

private theorem diff_spRad (h : sp u ≠ 0) :
    DifferentiableAt ℝ (fun z => rad (sp z)) u :=
  (differentiableAt_rad h).comp u (spCLM 3).differentiableAt

theorem temporal_rad_across (b : Bool) (g : Fabric) (h : sp u ≠ 0) :
    (ori .i (face b g) u).temporal (tx 0 (sp u)) ↔
      (ori .i (face (!b) g) (across u)).temporal (tx 0 (sp (across u))) := by
  have ha : sp (across u) ≠ 0 := rad_pos_iff.mp (by rw [rad_across h]; exact dual_pos _)
  have hr := rad_pos_iff.mpr h
  have hd := (cd_dual hr).differentiableAt (by simp)
  rw [← rising_rad h, ← rising_rad ha, ← rising_across b g h (diff_spRad ha),
      ← rising_comp (diff_spRad h) hd.hasDerivAt.neg (neg_pos.mpr (dual_deriv_neg hr))]
  refine rising_congr ?_
  filter_upwards [continuous_sp.continuousAt.eventually_ne h] with z hz
  exact congrArg Neg.neg (rad_across hz).symm

private theorem diff_tm (u : V 4) : DifferentiableAt ℝ (fun z => z 0) u :=
  differentiable_apply _ _

theorem temporal_time_across (b : Bool) (g : Fabric) (hr : 0.110 < rad (sp u)) :
    (ori .e (face b g) (switch u)).temporal (Pi.single 0 1) ↔
      (ori .i (face (!b) g) (across u)).temporal (Pi.single 0 1) := by
  have hu : sp u ≠ 0 := rad_pos_iff.mp (by linarith)
  rw [← rising_time, ← rising_time, ← (over_ie u).rising (diff_tm _),
      ← rising_across b g hu (diff_tm _)]
  apply rising_congr
  have hc : ContinuousAt (fun u => rad (sp u)) u :=
    (continuous_rad.comp continuous_sp).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hr)] with z hz
  change switch z 0 = -(across z 0)
  rw [switch_time, across_zero hz.le, radClock_eq ((by norm_num : (1:ℝ)/32 ≤ 0.110).trans hz.le)]
  ring

private theorem temporal_rad_e (g : Fabric) (h : sp u ≠ 0) :
    (ori .e g u).temporal (tx 0 (sp u)) ↔
      (ori .i g (switch u)).temporal (tx 0 (sp (switch u))) := by
  have hs : sp (switch u) ≠ 0 := by rwa [sp_switch]
  rw [← rising_rad h, ← rising_rad hs, ← (over_ei u).rising (diff_spRad hs)]
  exact rising_congr (.of_forall fun z => congrArg rad (sp_switch z).symm)

/-! ## The two-chamber criterion -/

private theorem same_orientation {c d : Cone 4}
    (hc : c.Good) (hd : d.Good) (hg : c.g = d.g)
    {p : V 4} (hpc : c.temporal p) (hpd : d.temporal p) : c = d := by
  calc
    c = Cone.ofTemporal c.g p := (hc.ofTemporal_eq hpc).symm
    _ = Cone.ofTemporal d.g p := by rw [hg]
    _ = d := hd.ofTemporal_eq hpd

private theorem rad_bounded {s : ℝ} (hs : s ∈ Icc 0.125 0.211) :
    dual s ∈ Icc 0.104 0.125 := by
  have h0 : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  exact ⟨dual_rear.le.trans (dual_anti.antitoneOn h0 (by norm_num) hs.2),
    (dual_anti.antitoneOn (by norm_num) h0 hs.1).trans_eq dual_rim⟩

/-- Criterion for `Base` on both faces, from purely shrinking-side hypotheses.
The one-chart input `light` just checks that in the dominant part of a
shrinking chart, the Cartesian clock is temporal, in the positive direction.

On the overlap we transfer *radial* temporality in the now known Cartesian
orientation. Since the orientation from each chart clock is also radially
temporal, the orientations must agree. The rear test is covered despite
being on a further-out collar (this motivated the particular choice of
`Mirror.speed`). -/
theorem base_of_chambers_given
    (light : ∀ {g : Fabric} {u}, rad (sp u) ≤ rim → Sliced (gi g u) →
      (0.12 ≤ rad (sp u) → (Cone.ofSlice (gi g u)).temporal (tx 0 (sp u))) →
      Sliced (met g (ofI u)) ∧ (ori .i g u).temporal (Pi.single 0 1))
    (hs : ∀ b u, rad (sp u) ≤ 0.14 → Sliced (gi (face b g) u))
    (hr : ∀ b u, rad (sp u) ∈ Icc 0.104 0.14 →
      (Cone.ofSlice (gi (face b g) u)).temporal (tx 0 (sp u))) :
    ∀ b, Base (face b g) := by
  have lit b u (hu : rad (sp u) ≤ 0.125) := light
    (hu.trans (by norm_num [rim])) (hs b u (hu.trans (by norm_num)))
    (fun h => hr b u ⟨le_trans (by norm_num) h, hu.trans (by norm_num)⟩)
  have g0 : Good g := by
    intro p hp
    obtain ⟨b, hp', h⟩ := own_exists hp
    have h2 := (sliced_face _ _ (ofI_ne _)).mp (lit b _ h).1
    rwa [← into, into_outof hp'] at h2
  have gb b : Good (face b g) :=
    fun _ hp => (sliced_face _ _ hp).mpr (g0 _ (turn_mem.mpr hp))
  have r0 b u (hu : rad (sp u) ∈ Icc 0.104 0.125) :
      (ori .i (face b g) u).temporal (tx 0 (sp u)) := by
    have hc := (gb b).cone .i u
    rw [← hc.slice_eq (lit b u hu.2).2]
    exact hr b u ⟨hu.1, hu.2.trans (by norm_num)⟩
  have r1 b u (hu : rad (sp u) ∈ Icc 0.125 0.211) :
      (ori .i (face b g) u).temporal (tx 0 (sp u)) := by
    have hu0 : sp u ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu.1)
    rw [temporal_rad_across _ _ hu0]
    exact r0 _ _ (by rw [rad_across hu0]; exact rad_bounded hu)
  have t b u (hu : rad (sp u) ≤ 0.14) :
      (ori .i (face b g) u).temporal (Pi.single 0 1) := by
    rcases le_total (rad (sp u)) 0.125 with h | h
    · exact (lit b u h).2
    · have e : ori .i (face b g) u = Cone.ofSlice (gi (face b g) u) :=
        same_orientation ((gb b).cone _ _) (hs b u hu).good rfl
          (r1 b u ⟨h, hu.trans (by norm_num)⟩) (hr b u ⟨le_trans (by norm_num) h, hu⟩)
      rw [e]
      exact (hs b u hu).temporal
  intro b
  refine ⟨gb b, t b, ?_, ?_⟩
  · intro v hv
    let u := switch v
    have hu : rad (sp u) ∈ Icc 0.112 0.14 := by rwa [sp_switch]
    have h : 0.110 < rad (sp u) := lt_of_lt_of_le (by norm_num) hu.1
    rw [← switch_switch v, temporal_time_across _ _ h]
    apply t
    rw [rad_across_collar ⟨h.le, hu.2.trans (by norm_num)⟩,
        div_le_iff₀ (lt_trans (by norm_num) h)]
    linarith only [hu.1]
  · intro u hu
    have hu0 : sp u ≠ 0 := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hu.1)
    rw [temporal_rad_e _ hu0]
    apply r1
    rw [sp_switch]
    exact ⟨le_trans (by norm_num) hu.1, hu.2.trans (by norm_num)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
