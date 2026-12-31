module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreezeAction
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Regular

/-!
# Around a shallow position in the annulus

Consequences of chart regularity, in particular for changes between
pocket and Cartesian coordinates in ADS dann:

* peer points, through free time and longitude shifts and angle turns;
* normalized Jacobian;
* arcs of observation positions with some fixed precision;
* recovering pocket arcs through perturbed observations, with a
  small price loss.

For the arc arguments one can be moving rapidly in time, or with
relatively low price in longitude, e.g. the arc might not fit inside
the neighborhood controlled by a width of the Jacobian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc Rotate T.Glide
open scoped Matrix

variable [Zoom] {b : Ann K} {w : ℝ} {u v : K4} {y : K}

/-! ## Pocket peers -/

/-- Peers differ by time and longitude shifts and angle deck translation. -/
structure Peer (b : Ann K) (u v : K4) : Prop where
  depth : u 2 = v 2
  turn : Turn ((u 3 - v 3) / b.a)

/-- The Cartesian symmetry for a pocket slide. -/
def wheel (b : Ann K) (t z : K) : Iso :=
  .az (t * b.pocketUnit * b.red) (z * b.pocketUnit / 3)

namespace Spring

theorem turn_zero : Turn 0 := by simp [Turn]

theorem turn_neg (h : Turn y) : Turn (-y) := by
  rw [Turn, neg_div]
  exact IntK.neg h

theorem turn_add {z : K} (h : Turn y) (k : Turn z) : Turn (y + z) := by
  rw [Turn, add_div]
  exact IntK.add h k

theorem wheel_zero : wheel b 0 0 = .ident := by simp [wheel]

theorem wheel_symm (t z : K) : (wheel b t z).symm = wheel b (-t) (-z) := by
  rw [wheel, wheel, Iso.symm_az, neg_mul, neg_mul, neg_mul, neg_div]

theorem exists_wheel (h : b.Regular w) (a z : K) :
    ∃ p q, Iso.az a z = wheel b p q := by
  refine ⟨a / b.red / b.pocketUnit, 3 * z / b.pocketUnit, ?_⟩
  rw [wheel, div_mul_cancel₀ _ h.pocketUnit_pos.ne', div_mul_cancel₀ _ h.red_pos.ne',
    div_mul_cancel₀ _ h.pocketUnit_pos.ne', mul_div_cancel_left₀ z (by norm_num : (3 : K) ≠ 0)]

theorem slide_pocket (t z : K) :
    b.pocket (slide t z u) =
      slide (t * b.pocketUnit * b.red) (z * b.pocketUnit / 3) (b.pocket u) := by
  funext i
  fin_cases i <;> simp [slide, Ann.pocket, add_mul, add_div]

theorem slide_chart (h : b.Regular w) (hu : u ∈ b.pocketBand) (t z : K) :
    b.pocketChart (slide t z u) = (wheel b t z).pos (b.pocketChart u) := by
  have hu' : b.pocket u ∈ b.band := hu
  simp only [Ann.pocketChart, Function.comp_apply, slide_pocket, wheel, Iso.pos_az]
  rw [h.chart_slide hu']
  funext i
  fin_cases i <;> rfl

theorem wheel_m (t z : K) : (wheel b t z).m = AxK.rotM (z * b.pocketUnit / 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Spring

open Spring

namespace Peer

theorem refl : Peer b u u := ⟨rfl, by rw [sub_self, zero_div]; exact turn_zero⟩

theorem symm (h : Peer b u v) : Peer b v u := by
  refine ⟨h.depth.symm, ?_⟩
  rw [← neg_sub (u 3), neg_div]
  exact turn_neg h.turn

theorem trans {s} (h : Peer b u v) (k : Peer b v s) : Peer b u s := by
  refine ⟨h.depth.trans k.depth, ?_⟩
  rw [← sub_add_sub_cancel (u 3) (v 3), add_div]
  exact turn_add h.turn k.turn

theorem of_slide (t z : K) : Peer b (slide t z u) u := by
  refine ⟨add_zero _, ?_⟩
  simpa only [slide, Pi.add_apply, Matrix.cons_val, add_zero, sub_self, zero_div] using turn_zero

theorem mem (h : Peer b u v) (hv : v ∈ b.pocketBand) : u ∈ b.pocketBand := by
  change b.Wide (b.atDepth (u 2))
  rwa [h.depth]

theorem shift (t z : K) (hy : Turn (y / b.a)) :
    Peer b (u + ![t, z, 0, y]) u := by
  refine ⟨add_zero _, ?_⟩
  simpa only [Pi.add_apply, Matrix.cons_val, add_sub_cancel_left] using hy

theorem flip (h : Peer b u v) : Peer b (T.Glide.flip u) (T.Glide.flip v) := by
  refine ⟨h.depth, ?_⟩
  simpa only [T.Glide.flip, Matrix.cons_val, neg_sub_neg] using h.symm.turn

theorem of_chart (h : b.Regular w) (hu : u ∈ b.pocketBand) (hv : v ∈ b.pocketBand)
    (e : b.pocketChart u = b.pocketChart v) : Peer b u v := by
  have hu' : b.pocket u ∈ b.band := hu
  have hv' : b.pocket v ∈ b.band := hv
  refine ⟨?_, ?_⟩
  · rw [← Cove.level h hu, ← Cove.level h hv, e]
  · rw [sub_div]
    exact ((h.chart_eq hu' hv').mp e).2.2.2

theorem of_wheel (h : b.Regular w) (hu : u ∈ b.pocketBand) (hv : v ∈ b.pocketBand)
    {t z : K} (e : b.pocketChart u = (wheel b t z).pos (b.pocketChart v)) :
    Peer b u v := by
  rw [← slide_chart h hv] at e
  exact (of_chart h hu ((of_slide ..).mem hv) e).trans (of_slide ..)

theorem chart (p : Peer b u v) (h : b.Regular w) (hv : v ∈ b.pocketBand)
    (htu : u 0 = v 0) (hzu : u 1 = v 1) : b.pocketChart u = b.pocketChart v := by
  have hu' : b.pocket u ∈ b.band := p.mem hv
  have hv' : b.pocket v ∈ b.band := hv
  refine (h.chart_eq hu' hv').mpr ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Ann.pocket, Pi.sub_apply, Matrix.cons_val, htu, hzu, p.depth, sub_self]
  · exact turn_zero
  · rw [← sub_div]
    exact p.turn

theorem metric [PocketTheory] (p : Peer b u v) (h : b.Regular w) (hv : v ∈ b.pocketBand) :
    b.gPocket u = b.gPocket v := by
  rw [← h.pocket_slide hv (u 0 - v 0) (u 1 - v 1),
      ← h.pocket_deck ((of_slide ..).mem hv) p.turn]
  congr 1
  rw [mul_div_cancel₀ _ h.a.pos.ne']
  funext i
  simp only [slide, Pi.add_apply]
  fin_cases i <;> simp [p.depth]

end Peer

namespace Spring

theorem shift_chart (h : b.Regular w) (hu : u ∈ b.pocketBand)
    (t z : K) (hy : Turn (y / b.a)) :
    b.pocketChart (u + ![t, z, 0, y]) = (wheel b t z).pos (b.pocketChart u) := by
  rw [← slide_chart h hu]
  exact ((Peer.shift t z hy).trans (Peer.of_slide ..).symm).chart h
    ((Peer.of_slide ..).mem hu) rfl rfl

/-! ## Point prices -/

theorem three : ExactPrice 0 (3 : K) := by
  refine ⟨.ofNat _, fun h => ?_⟩
  have := h.abs_lt_mon
  norm_num at this

theorem red (h : b.Regular w) : ExactPrice 0 b.red := by
  rw [h.red]
  simpa only [zero_div] using three.sqrt (by norm_num)

theorem unit (h : b.Regular w) : Pos (2 * w) b.pocketUnit := by
  refine ⟨h.pocketUnit_pos, ?_, ?_⟩
  · rw [Spine.pocketUnit, div_eq_mul_inv]
    rw [two_mul, neg_add]
    exact h.len.val.mul h.a.inv
  · rw [Spine.pocketUnit, inv_div, div_eq_mul_inv]
    rw [two_mul, neg_add]
    exact h.a.val.mul h.len.inv

theorem low_unit (h : b.Regular w) : Low (2 * w) b.pocketUnit :=
  Cove.pos_low (unit h)

theorem price_metric (h : b.Regular w) (hu : u ∈ b.pocketBand) : Price 0 (b.gPocket u) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [← sub_add_cancel (b.gPocket u i j) (Meridian.mink i j)]
  apply Price.add
  · exact Price.one.of_abs_le ((Cove.close h hu).bound i j |>.trans (by norm_num))
  · fin_cases i <;> fin_cases j <;>
      first | exact Price.zero | exact Price.one | exact Price.one.neg

private theorem gram_price : Price 0 (Meridian.nullGram : Mat K) := by
  refine price_matrix_iff.mpr fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact Price.zero | exact Price.one | exact Price.one.neg

section

variable [MeridianTheory]

theorem price_metric_inv (h : b.Regular w) (hu : u ∈ b.pocketBand) :
    Price 0 (b.gPocket u)⁻¹ := by
  have f := MeridianTheory.isFrame (Cove.close h hu) false
  rw [f.g_inv]
  simpa only [add_zero] using (f.price.matMul gram_price).matMul f.price.transposeZ

theorem low_metric (h : b.Regular w) (hu : u ∈ b.pocketBand) :
    Low 0 (b.gPocket u).det := by
  have f := MeridianTheory.isFrame (Cove.close h hu) false
  have e := (price_metric_inv h hu).detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_zero] at e
  simpa only [inv_inv, neg_zero] using e.inv (inv_ne_zero f.g_det)

variable [StaffTheory]

theorem low_N (h : b.Regular w) (hu : u ∈ b.pocketBand)
    (pg : Price 0 (b.gCart (b.pocketChart u))) : Low 0 (Mer.N b u).det := by
  intro bad
  apply low_metric h hu
  have bars := (StaffTheory.line h).bars hu
  rw [← bars.basis, Matrix.det_mul]
  simpa only [add_zero, mul_zero] using
    (bars.price.transposeZ.matMul pg).detZ.mul_high bad

end

/-! ## Ordinary disc widths -/

variable [ArcTheory]

omit [ArcTheory] in
private theorem proj (i : Fin 4) :
    ShiftRate 0 Set.univ (fun x : K4 => x i) :=
  (ShiftRate.id le_rfl).apply i

theorem pocket (h : b.Regular w) : ShiftRate (2 * w) Set.univ b.pocket := by
  have hw := h.width
  have hw₂ : 0 ≤ 2 * w := by rarith [hw]
  apply ShiftRate.pi
  intro i
  simp only [Ann.pocket, Ann.atDepth, div_eq_mul_inv]
  fin_cases i
  · have p : Price (-0) b.red := by rw [neg_zero]; exact (red h).price
    exact (((proj 0).smul_const (unit h).val hw₂).smul_const p le_rfl).mono (by rarith)
  · exact (((proj 1).smul_const (unit h).val hw₂).smul_const three.inv.price le_rfl).mono
      (by rarith)
  · exact ((ShiftRate.const b.pdag).add ((proj 2).smul_const h.a.inv hw)).mono (by rarith [hw])
  · exact ((proj 3).smul_const h.a.inv hw).mono (by rarith [hw])

theorem unpocket (h : b.Regular w) : ShiftRate (2 * w) Set.univ b.unpocket := by
  have hw := h.width
  have hw₂ : 0 ≤ 2 * w := by rarith [hw]
  apply ShiftRate.pi
  intro i
  simp only [Ann.unpocket, Ann.x, div_eq_mul_inv]
  fin_cases i
  · exact (((proj 0).smul_const (red h).inv.price le_rfl).smul_const (unit h).inv hw₂).mono
      (by rarith)
  · have p : Price (-0) (3 : K) := by rw [neg_zero]; exact three.price
    exact (((proj 1).smul_const p le_rfl).smul_const (unit h).inv hw₂).mono (by rarith)
  · exact (((proj 2).sub (.const b.pdag)).const_smul h.a.val hw).mono (by rarith [hw])
  · exact ((proj 3).smul_const h.a.val hw).mono (by rarith [hw])

theorem chart (h : b.Regular w) :
    ShiftRate (3 * w) b.pocketBand b.pocketChart :=
  (h.chart_reg.comp ((pocket h).restrict (Set.subset_univ _)) (fun _ hx => hx)
    h.width).mono (by rarith)

/-- Return from Cartesian near the position `p.1`:
lift with Cartesian displacement `p.2`. -/
def patch (b : Ann K) (p : K4 × K4) : K4 :=
  let q := b.pocket p.1
  b.unpocket (b.unchart (q 1, q 3) (b.chart q + p.2))

theorem patch_rate (h : b.Regular w) :
    ShiftRate (6 * w) (b.pocketBand ×ˢ {0}) (patch b) := by
  have hw := h.width
  have hw₂ : 0 ≤ 2 * w := by rarith [hw]
  have start : ShiftRate 0 (b.pocketBand ×ˢ ({0} : Set K4)) id := ShiftRate.id le_rfl
  have q := (pocket h).comp start.fst (fun _ _ => trivial) hw₂
  have xy := ((chart h).comp start.fst (fun _ hx => hx.1) (by rarith [hw])).add
    (start.snd.mono (by rarith [hw]))
  have c := ((q.apply 1).pair (q.apply 3)).mono (show _ ≤ 0 + 3 * w by rarith [hw])
  refine ((unpocket h).comp (h.unchart_reg.comp (c.pair xy) ?_ hw)
      (fun _ _ => trivial) hw₂).mono (by rarith)
  rintro ⟨u, d⟩ ⟨hu, (rfl : d = 0)⟩
  change b.Branch (b.pocket u 1, b.pocket u 3) (b.pocketChart u + 0)
  rw [add_zero]
  exact ⟨b.pocket u, hu, by simp, by simp, rfl⟩

omit [ArcTheory] in
theorem level_high (h : b.Regular w) {x x' : K4} {r}
    (hd : High r (x - x')) : High (r - w) (b.level x - b.level x') := by
  have p : Price 0 b.a := Price.one.of_abs_le (by rw [abs_of_pos h.a.pos, abs_one]; exact h.a_le)
  unfold Ann.level Ann.x
  rw [← mul_sub, sub_sub_sub_cancel_right]
  simpa only [zero_add] using p.mul_high (h.pitch_high hd)

theorem patch_lifts (h : b.Regular w) (hu : High w (u 2))
    {d : K4} {r} (hd : High r d) (hr : 3 * w ≤ r) :
    patch b (u, d) ∈ b.pocketBand ∧ b.pocketChart (patch b (u, d)) = b.pocketChart u + d ∧
      High (r - 3 * w) (patch b (u, d) - u) := by
  have hw := h.width
  let x := b.pocketChart u + d
  have hb := Cove.band h hu
  have hq : b.pocket u ∈ b.band := hb
  have hd : High r (x - b.pocketChart u) := by simpa [x] using hd
  have hx : x ∈ b.tube := by
    apply Cove.tube h
    have hs := (level_high h hd).mono (show w ≤ _ by rarith [hr, hw])
    rw [Cove.level h hb] at hs
    simpa only [sub_add_cancel] using hs.add hu
  obtain ⟨hp, he, hl⟩ := h.invert_close hq hx (by rarith [hr, hw]) hd
  rw [patch]
  refine ⟨?_, ?_, ?_⟩
  · change b.pocket (b.unpocket _) ∈ b.band
    rwa [h.pocket_unpocket]
  · rwa [Ann.pocketChart, Function.comp_apply, h.pocket_unpocket]
  · have hs := (unpocket h).high_diff trivial hl (by rarith [hr])
    rw [h.unpocket_pocket] at hs
    exact hs.mono (by rarith)

/-- A local inverse branch for the chart. -/
theorem branch (h : b.Regular w) (hu : High (10 * w) (u 2)) :
    ∃ i, Hol i (disc (400 * w) (b.pocketChart u)) ∧
      Set.MapsTo i (disc (400 * w) (b.pocketChart u)) (disc (100 * w) u) ∧
      Set.LeftInvOn i b.pocketChart (disc (400 * w) u) ∧
      Set.RightInvOn i b.pocketChart (disc (400 * w) (b.pocketChart u)) := by
  have hw := h.width
  have hu₀ := hu.mono (show w ≤ _ by rarith [hw])
  let j := fun x => patch b (u, x - b.pocketChart u)
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · refine ((patch_rate h).hol (u, 0) ⟨Cove.band h hu₀, rfl⟩).comp
      ((Hol.const u).pair (Hol.id.sub (.const _))) ?_
    intro x hx
    have h₁ : High (6 * w) (u - u) := by rw [sub_self]; exact High.zero
    have h₂ : High (6 * w) (x - b.pocketChart u - 0) := by
      rw [sub_zero]
      exact High.mono hx (by rarith [hw])
    exact h₁.pair h₂
  · intro x hx
    exact (patch_lifts h hu₀ hx (by rarith [hw])).2.2.mono (by rarith [hw])
  · intro v hv
    have hv' : b.pocket v ∈ b.band := by
      apply Cove.band h
      have hv₂ : High w (v 2 - u 2) := (High.apply hv 2).mono (by rarith [hw])
      simpa only [sub_add_cancel] using hv₂.add hu₀
    have near := ((pocket h).high_diff trivial hv (by rarith [hw])).mono (show 0 ≤ _ by rarith [hw])
    have bound (i : Fin 4) : |b.pocket v i - b.pocket u i| < 2 :=
      (near.apply i).abs_lt_mon.trans (by norm_num)
    change b.unpocket (b.unchart _ (b.pocketChart u + (b.pocketChart v - b.pocketChart u))) = _
    rw [add_sub_cancel, Ann.pocketChart, Function.comp_apply, h.unchart_chart hv', h.unpocket_pocket]
    · exact bound _
    · exact bound _
  · intro x hx
    simpa only [add_sub_cancel] using (patch_lifts h hu₀ hx (by rarith [hw])).2.1

end Spring

/-! ## Sweeping arcs -/

/-- Arc in the pocket band; changes may be relatively rapid in
longitude and uncontrolled in time. -/
structure Sweep (b : Ann K) (w ω : ℝ) (u : K → K4) : Prop where
  regular : b.Regular w
  wage : 0 ≤ ω
  arc : Arc u
  band : Set.MapsTo u delta b.pocketBand
  depth : ∀ s ∈ delta, High (10 * w + ω) (u s 2 - u 0 2)
  angle : ∀ s ∈ delta, High (10 * w + ω) (u s 3 - u 0 3)
  longitude : ∀ s ∈ delta, High ω (u s 1 * b.pocketUnit / 3 - u 0 1 * b.pocketUnit / 3)

namespace Spring

/-- Forget the motion in time and longitude. -/
def parked (u : K4) : K4 := ![0, 0, u 2, u 3]

theorem unpark : slide (u 0) (u 1) (parked u) = u := by
  funext i
  simp only [slide, Pi.add_apply]
  fin_cases i <;> simp [parked]

abbrev into (b : Ann K) (u : K4) := wheel b (u 0) (u 1)

theorem into_chart (h : b.Regular w) (hu : u ∈ b.pocketBand) :
    (into b u).pos (b.pocketChart (parked u)) = b.pocketChart u := by
  have hp : parked u ∈ b.pocketBand := hu
  rw [← slide_chart h hp, unpark]

theorem price_az (z : K) : Price 0 (Iso.azMat z) := by
  refine price_matrix_iff.mpr fun i j => ?_
  simp only [Iso.azMat, Matrix.of_apply]
  split
  · exact Price.one
  · exact Price.one
  · exact Price.cos _
  · exact Price.cos _
  · exact Price.sin _
  · exact (Price.sin _).neg
  · exact Price.zero

theorem high_azMat {p} {y z : K} (h : High p (y - z)) :
    High p (Iso.azMat y - Iso.azMat z) := by
  obtain ⟨q, hq, h⟩ := h
  refine ⟨q, hq, price_matrix_iff.mpr fun i j => ?_⟩
  simp only [Iso.azMat, Matrix.sub_apply, Matrix.of_apply]
  split
  · rw [sub_self]; exact Price.zero
  · rw [sub_self]; exact Price.zero
  · exact h.cos_sub
  · exact h.cos_sub
  · exact h.sin_sub
  · rw [neg_sub_neg]; exact h.sin_sub.sub_symm
  · rw [sub_self]; exact Price.zero

end Spring

namespace Sweep

variable {u : K → K4} {ω : ℝ} (h : Sweep b w ω u)

include h

theorem parked_band {s} (hs : s ∈ delta) : parked (u s) ∈ b.pocketBand :=
  h.band hs

theorem parked_arc : Arc (fun s => parked (u s)) := by
  refine arc_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact Arc.const 0
  · exact Arc.const 0
  · exact h.arc.apply 2
  · exact h.arc.apply 3

theorem parked_high {s} (hs : s ∈ delta) :
    High (10 * w + ω) (parked (u s) - parked (u 0)) := by
  refine high_pi_iff.mpr fun i => ?_
  simp only [Pi.sub_apply, parked]
  have h0 : High (10 * w + ω) ((0 : K) - 0) := by rw [sub_self]; exact High.zero
  fin_cases i
  · exact h0
  · exact h0
  · exact h.depth s hs
  · exact h.angle s hs

private theorem longitude_mem {s} (hs : s ∈ delta) :
    u s 1 * b.pocketUnit / 3 ∈ disc 0 (u 0 1 * b.pocketUnit / 3) :=
  (h.longitude s hs).mono h.wage

private theorem longitude_arc : Arc (fun s => u s 1 * b.pocketUnit / 3) := by
  simp only [div_eq_mul_inv]
  exact ((h.arc.apply 1).mul (.const _)).mul (.const _)

theorem into_arc [ElemTheory] : Arc (fun s => (into b (u s)).m) :=
  Iso.azMat_arc h.longitude_arc (fun _ => h.longitude_mem)

theorem chart_arc [ArcTheory] [ElemTheory] : Arc (b.pocketChart ∘ u) := by
  have p := ((chart h.regular).hol _ (h.parked_band zero_mem_delta)).arc h.parked_arc
    (fun _ hs => (h.parked_high hs).mono (by rarith [h.wage, h.regular.width]))
  have t := ((h.arc.apply 0).mul (.const b.pocketUnit)).mul (.const b.red)
  exact (Iso.pos_arc t h.longitude_arc p (fun _ => h.longitude_mem)).congr
    fun _ hs => into_chart h.regular (h.band hs)

section
variable [PocketTheory]

private theorem metric_park {s} (hs : s ∈ delta) :
    b.gPocket (u s) = b.gPocket (parked (u s)) := by
  simpa only [unpark] using h.regular.pocket_slide (h.parked_band hs) (u s 0) (u s 1)

theorem metric_arc : Arc (b.gPocket ∘ u) := by
  have hp := h.regular.pocket_reg.hol _ (h.parked_band zero_mem_delta)
  exact (hp.arc h.parked_arc (fun _ hs =>
    (h.parked_high hs).mono (by rarith [h.wage, h.regular.width]))).congr
      fun _ hs => (h.metric_park hs).symm

theorem metric_high [ArcTheory] {s} (hs : s ∈ delta) :
    High ω (b.gPocket (u s) - b.gPocket (u 0)) := by
  rw [h.metric_park hs, h.metric_park zero_mem_delta]
  exact (h.regular.pocket_reg.high_diff (h.parked_band zero_mem_delta) (h.parked_high hs)
    (by rarith [h.wage, h.regular.width])).mono (by rarith [h.regular.width])

end

section
variable [StaffTheory]

private theorem N_park {s} (hs : s ∈ delta) :
    Mer.N b (u s) = (into b (u s)).m * Mer.N b (parked (u s)) := by
  have hp := ((StaffTheory.line h.regular).bars (h.parked_band hs)).slide (u s 0) (u s 1)
  rwa [unpark, ← wheel_m (u s 0)] at hp

theorem N_arc [ElemTheory] : Arc (Mer.N b ∘ u) := by
  have hp := (StaffTheory.line h.regular).hol_N (h.parked_band zero_mem_delta)
  exact (h.into_arc.mul (hp.arc h.parked_arc
    (fun _ hs => (h.parked_high hs).mono (by rarith [h.wage, h.regular.width])))).congr
      fun _ hs => (h.N_park hs).symm

theorem N_high [ArcTheory] (hd : High w (u 0 2)) {s} (hs : s ∈ delta) :
    High ω (Mer.N b (u s) - Mer.N b (u 0)) := by
  have line := StaffTheory.line h.regular
  have bound : ∀ v ∈ disc (5 * w) (parked (u 0)), Price 0 (Mer.N b v) := by
    intro v hv
    apply (line.bars _).price
    refine Cove.band h.regular ?_
    have hx : High w (v 2 - u 0 2) := (High.apply hv 2).mono (by rarith [h.regular.width])
    simpa only [sub_add_cancel] using hx.add hd
  have hp₀ := h.parked_band zero_mem_delta
  have hh := h.parked_high hs
  have hn := (line.hol_N hp₀).high_sub_disc bound
    (hh.mono (by rarith [h.wage, h.regular.width])) mem_disc_self hh
  rw [h.N_park hs, h.N_park zero_mem_delta]
  have ha : High ω ((into b (u s)).m - (into b (u 0)).m) :=
    high_azMat (h.longitude s hs)
  have pm : Price 0 (into b (u s)).m := price_az _
  refine High.sub_trans (b := (into b (u s)).m * Mer.N b (parked (u 0))) ?_ ?_
  · rw [← mul_sub]
    exact (pm.mul_high hn).mono (by rarith [h.regular.width])
  · rw [← sub_mul]
    exact (ha.mul_price (line.bars hp₀).price).mono (by rarith)

end

/-- Lifting a small perturbation of the Cartesian observations. -/
theorem perturb [ArcTheory] [ElemTheory] (hd : High w (u 0 2))
    {r : ℝ} (hr : 6 * w ≤ r) {x : K → K4} (hx : Arc x)
    (hnear : ∀ s ∈ delta, High r (x s - b.pocketChart (u s))) :
    ∃ v, Arc v ∧ Set.MapsTo v delta b.pocketBand ∧
      Set.EqOn (b.pocketChart ∘ v) x delta ∧
      ∀ s ∈ delta, High (r - 3 * w) (v s - u s) := by
  have hw := h.regular.width
  let d := fun s => (into b (u s)).mᵀ *ᵥ (x s - b.pocketChart (u s))
  have ad : Arc d := h.into_arc.transposeZ.mulVecZ (hx.sub h.chart_arc)
  have high (s) (hs : s ∈ delta) : High r (d s) := by
    have p : Price 0 (into b (u s)).m := price_az _
    obtain ⟨q, hq, hq'⟩ := hnear s hs
    exact (p.transposeZ.mulVec hq').high (by rwa [zero_add])
  let v := fun s => patch b (parked (u s), d s)
  have av : Arc v := by
    refine ((patch_rate h.regular).hol (_, 0)
      ⟨h.parked_band zero_mem_delta, rfl⟩).arc (h.parked_arc.pair ad) ?_
    intro s hs
    have ha := (h.parked_high hs).mono (show 6 * w ≤ _ by rarith [hw, h.wage])
    exact ha.pair (show High (6 * w) (d s - 0) by rw [sub_zero]; exact (high s hs).mono hr)
  have shallow (s) (hs : s ∈ delta) : High w (parked (u s) 2) := by
    change High w (u s 2)
    have hs' := (h.depth _ hs).mono (show w ≤ _ by rarith [hw, h.wage])
    simpa only [sub_add_cancel] using hs'.add hd
  have lift (s) (hs : s ∈ delta) :=
    patch_lifts h.regular (shallow s hs) (high s hs) (by rarith [hw, hr])
  refine ⟨fun s => slide (u s 0) (u s 1) (v s), ?_, ?_, ?_, ?_⟩
  · refine av.add (arc_pi_iff.mpr fun i => ?_)
    fin_cases i
    · exact h.arc.apply 0
    · exact h.arc.apply 1
    · exact Arc.const 0
    · exact Arc.const 0
  · exact fun s hs => (Peer.of_slide ..).mem (lift s hs).1
  · intro s hs
    obtain ⟨hv, he, _⟩ := lift s hs
    change v s ∈ b.pocketBand at hv
    change b.pocketChart (v s) = _ at he
    rw [Function.comp_apply, slide_chart h.regular hv, he, Iso.pos_add]
    change (into b (u s)).pos _ + (into b (u s)).m *ᵥ d s = _
    unfold d
    rw [into_chart h.regular (h.band hs), Matrix.mulVec_mulVec, Iso.orth',
      Matrix.one_mulVec, add_sub_cancel]
  · intro s hs
    have e : slide (u s 0) (u s 1) (v s) - u s = v s - parked (u s) := by
      nth_rw 3 [← unpark (u := u s)]
      exact add_sub_add_right_eq_sub ..
    rw [e]
    exact (lift s hs).2.2

end Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
