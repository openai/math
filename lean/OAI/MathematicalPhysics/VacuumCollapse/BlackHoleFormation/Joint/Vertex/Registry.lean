module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Witness
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchIFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.AJTide
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Wedge
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.NoRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Conformal tip obstruction for the merger chambers

The provider `ready` assembles the geometric proof with existing chamber
inputs. In particular, the **same station tide test** used in
`SmoothBranching.Tip.Impl` suffices. Here we also use vacuum.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.World SmoothBranching.BaseStation SmoothBranching.Merger
open scoped SmoothBranching.Assembly.Merger

private def tube : Set X := {x | rad (sp x) < 0.1302}

private lemma open_tube : IsOpen tube :=
  isOpen_lt (continuous_rad.comp Tip.cont_sp) continuous_const

private lemma inside : cylinder ⊆ tube :=
  fun _ h => (show rad _ ≤ rim from h).trans_lt (by norm_num [rim])

variable [BaseStation] [BaseOK]

private lemma self_window (k : ℤ) :
    Coord.window gi (k • P) (Real.exp (-(k • P))) = gi := by
  have period : Function.Periodic BaseStation.i (tx (k • P) 0) := by
    have e : tx (k • P) 0 = k • (tx P 0 : X) := by
      rw [zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]
    exact e.symm ▸ BaseOK.period_i.zsmul k
  funext x
  simp only [Coord.window, BaseStation.gi, contracting, stamp, Pi.zero_apply, add_zero,
    Pi.add_apply, tx_zero, smul_smul]
  rw [add_comm (tx _ _), period, sq, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]
  congr 2
  ring

variable [Run] [IField] [ITracks]

attribute [local irreducible] IField.unit

private def phase (k : ℕ) : ℝ := k * P
private def lengthUnit (n k : ℕ) := IField.unit n (phase k)
private def view (n k : ℕ) := Coord.window (IField.phys n) (phase k) (lengthUnit n k)

/-- Shifted-window convergence on the entire tube (extend to negative times). -/
private lemma limit (n : ℕ) {x} (hx : x ∈ tube) :
    TendsCAt 20 atTop (view n) gi x := by
  have le : (20:ℕ∞ω) ≤ order Run.r := by
    exact_mod_cast show 20 ≤ order Run.r by unfold order; omega
  obtain ⟨m, hm⟩ := exists_nat_gt ((-IField.margin - x 0)/P)
  have s : -IField.margin < (tx (phase m) 0 + x : X) 0 := by
    rw [Pi.add_apply, tx_zero, ← sub_lt_iff_lt_add]
    exact (div_lt_iff₀ BaseOK.P_pos).mp hm
  have r : tx (phase m) 0 + x ∈ tube := by
    rwa [tube, mem_ofPred, sp_add, sp_tx, zero_add]
  have t := (tendsto_deeper_mk n).comp (tendsto_sub_atTop_nat m)
  have w := ((ITracks.window s r).of_le le).reindex t
  have pre : ContDiffAt ℝ 20 (fun y => tx (phase m) 0 + y) x :=
    contDiffAt_const.add contDiffAt_id
  have scale := (((ITracks.unit_ratio (phase m)).comp t).pow 2).inv₀
    (pow_ne_zero _ (Real.exp_ne_zero _))
  have both := (tendsCAt_const scale).smul (pre.tendsCAt.andThen w)
  have eq : Coord.window gi (phase m) (Real.exp (-phase m)) = gi := by
    simpa only [zsmul_eq_mul, Int.cast_natCast, phase] using self_window m
  refine both.congr ?_ (Eventually.of_forall (congrFun eq))
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop m)] with ⟨k,y⟩ hk
  have shift : ((k-m : ℕ) : ℝ) * P + m*P = k*P := by
    rw [← add_mul, Nat.cast_sub hk, sub_add_cancel]
  simp only [Function.comp_apply, Coord.window, view, phase, lengthUnit, smul_smul]
  rw [← add_assoc, ← tx_add, shift, zero_add, div_pow, div_eq_mul_inv, mul_inv, inv_inv,
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (IField.unit_pos ..).ne'), mul_one]

private lemma shrink (n : ℕ) : Tendsto (lengthUnit n) atTop (𝓝 0) := by
  -- As in the isometric tip proof.
  refine (summable_of_ratio_test_tendsto_lt_one
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos BaseOK.P_pos))
    (.of_forall fun _ => (IField.unit_pos ..).ne') ?_).tendsto_atTop_zero
  simp only [phase, Real.norm_of_nonneg (IField.unit_pos ..).le, Nat.cast_add,
    Nat.cast_one, add_mul, one_mul]
  exact (ITracks.unit_ratio P).comp (tendsto_deeper_mk n)

variable [IBase]

private def chamber (n : ℕ) : Cell :=
  ⟨IField.phys n, {x | -IField.margin < x 0} ∩ tube⟩

omit [BaseOK] [Run] [IField] [ITracks] in
private lemma sliced {x} (hx : x ∈ tube) : Sliced (gi x) :=
  (IBase.sliced x ((show rad (sp x) < _ from hx).trans (by norm_num))).smul (Real.exp_pos _)

private lemma station [Emitter.Tide] : PeriodicTest gi P where
  period_pos := BaseOK.P_pos
  periodic k := ⟨_, Real.exp_ne_zero _, self_window k⟩
  metric x hx :=
    ⟨((limit 0 (inside hx)).of_le (by decide : (2:ℕ∞ω) ≤ 20)).contDiffAt,
      (open_tube.eventually_mem (inside hx)).mono (fun _ h => (sliced h).isSymm),
      (sliced (inside hx)).det_ne⟩
  slices x hx := (sliced (inside hx)).spacelikeTime
  test := by
    rintro ⟨z, hz, stay, flat⟩
    obtain ⟨t, ht, no⟩ := Emitter.Tide.test z stay hz
    exact no (flat t ht.le).2

variable [Emitter.Tide] [Slope.API] [Slope.GeoAPI] [Slope.CompactAPI]

private lemma echo (n : ℕ) (v : (chamber n).Vacuum) : Echo (chamber n) Tip.endI where
  vacuum := v
  cover u a ha := by
    have pos := BaseOK.P_pos
    let k i := ⌊a i 0 / P⌋₊
    have ta := tendsto_comap_iff.mp (ha.mono_right inf_le_left)
    have high : Tendsto k u atTop := tendsto_nat_floor_atTop.comp (ta.atTop_div_const pos)
    let w : Window := ⟨phase ∘ k, lengthUnit n ∘ k, gi⟩
    refine ⟨w, cylinder, ?_, ?_, ?_, (shrink n).comp high, station.no_ray⟩
    · have bounded : ∀ᶠ i in u, a i - w.shift i ∈ Tip.tube 0 P := by
        filter_upwards [ha.eventually (show ∀ᶠ x in Tip.endI, x ∈ iCoords from Tip.iCoords_endI)]
          with i hi
        rw [Window.shift, Tip.tube, mem_ofPred, sp_sub, sp_tx, sub_zero, Tip.slice,
          Pi.sub_apply, tx_zero]
        have lo := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg hi.1 pos.le))
        have up := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one (a i 0 / P))
        rw [add_mul, one_mul] at up
        exact ⟨⟨sub_nonneg.mpr lo, sub_le_iff_le_add'.mpr up.le⟩, hi.2⟩
      obtain ⟨p, -, t⟩ := Tip.tube_compact.ultrafilter_le_nhds
        (u.map fun i => a i - w.shift i) (le_principal_iff.mpr bounded)
      exact ⟨p, t⟩
    · intro b tb p tp
      refine isCompact_disk.isClosed.mem_of_tendsto ((Tip.cont_sp.tendsto _).comp tp) ?_
      filter_upwards [tb Tip.iCoords_endI] with i hi
      simp only [Function.comp_apply, sp_sub, Window.shift, sp_tx, sub_zero]
      exact hi.2
    · intro p hp
      have near := open_tube.eventually_mem (inside hp)
      refine ⟨.of_forall (fun _ => IField.unit_pos ..), ?_, near.mono fun _ h =>
        ⟨(limit n h).reindex high, sliced h⟩⟩
      have ph : Tendsto w.a u atTop :=
        (tendsto_natCast_atTop_atTop.comp high).atTop_mul_const pos
      have top := (ph.comp tendsto_fst).atTop_add ((Tip.continuous_slice.tendsto p).comp tendsto_snd)
      filter_upwards [top.eventually (eventually_gt_atTop (-IField.margin)),
        tendsto_snd.eventually near] with q time space
      refine ⟨?_, ?_⟩
      · simpa only [mem_ofPred, Window.shift, Pi.add_apply, tx_zero,
          Function.comp_apply, Tip.slice] using time
      · rwa [tube, mem_ofPred, sp_add, Window.shift, sp_tx, zero_add]

public theorem ready [Stride] [EField] [FlatRun] [IFacts]
    [CurvatureAPI] [ConformalAPI] [Frames] : Ready := by
  constructor
  filter_upwards [IFacts.smooth, IFacts.vac, ITracks.temporal] with n sm vac time
  have sl : ∀ x ∈ (chamber n).U, Sliced (IField.phys n x) :=
    fun x hx => (sm x hx.1 hx.2).2
  have sub : iCoords ⊆ (chamber n).U :=
    fun _ h => ⟨(neg_neg_of_pos IField.margin_pos).trans_le h.1, inside h.2⟩
  refine Wedge.test (echo n ?_) (mem_of_superset Tip.iCoords_endI sub) ?_
  · refine ⟨⟨Lor.regular_ofSlice sl
      ((isOpen_lt continuous_const Tip.continuous_slice).inter open_tube)
      (fun x hx => (sm x hx.1 hx.2).1.contDiffWithinAt), sl⟩, fun x hx => ?_⟩
    change Coord.ricci (IField.phys n) x = 0
    rw [vac x hx.1 hx.2, FlatRun.zero, zero_smul]
  · refine ⟨Lor.temporalOn_ofSlice (fun _ h => sl _ (sub h)), fun x hx e => ⟨?_, ?_⟩⟩
    · exact (cdAt_iff_contDiffAt (flat 4) line).mpr
        (((contDiff_apply ℝ ℝ 0).comp contDiff_switch).contDiffAt.of_le (by decide))
    · intro v hv ne
      rw [jac_mulVec]
      exact time x hx.1 (by rw [radClock_eq_zero.mpr e]; exact ⟨le_rfl, zero_le_one⟩) v hv ne

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Vertex.ready

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
