module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Area.Static.Pantry
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Wave
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Weave.GevreyEnvelopesInDesign


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Area.Static

open Set Filter VortexLayer
open scoped ContDiff Topology FastVector

/-!
## Geometry of marked pages

Work in the U flat coordinates. A mark is a real longitude `m`
in the span lattice; the corresponding page has width `span`.
The page weight will be zero except in a much narrower window
about the mark, where the port embedding in Cartesian cells
is locally a horizontal shear with vertical stretch Sc².
Moreover there are low-slope bounds in the rooms there
(`Exit.marked`, used for jet estimates).
-/

section Pages

open VortexWinding Purify

/-! ### Page bookkeeping -/

def window (d : Rigging) := d.h ^ 2 / d.p.tierBudget 32000

attribute [trop_rule] window.eq_1

def Mark (d : Rigging) (m : ℝ) : Prop := ∃ j : ℤ, m = j * d.span

def lo (d : Rigging) (m : ℝ) := m - d.span / 2
def hi (d : Rigging) (m : ℝ) := m + d.span / 2

def nearest (d : Rigging) (z : ℝ) : ℝ := round (z / d.span) * d.span

/-- Assignment of z to a mark; allows some overlap (where weight zero). -/
def Here (d : Rigging) (m z : ℝ) : Prop :=
  Mark d m ∧ |z - m| < 0.6 * d.span

variable {d : Rigging} {m z : ℝ}

lemma Mark.next (h : Mark d m) : Mark d (m + d.span) := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨j + 1, by simp [add_mul]⟩

lemma Here.open_right (h : Here d m z) : ∀ᶠ s in 𝓝 z, Here d m s := by
  refine (Metric.isOpen_ball.eventually_mem ?_).mono (fun _ hs => ⟨h.1, hs⟩)
  exact h.2

lemma Here.period (h : Here d m z) (ok : d.OK) :
    Here d (m + d.U.per) (z + d.U.per) := by
  refine ⟨?_, by simpa using h.2⟩
  obtain ⟨j, rfl⟩ := h.1
  obtain ⟨k, hk⟩ := ok.exit.peri
  change d.U.per = _ at hk
  exact ⟨j + k, by simp [hk, add_mul]⟩

variable (h : d.OK)
include h

lemma span_range : d.port.δ * d.h ^ 2 ≤ d.span ∧ d.span ≤ d.p.tierBudget 171000 * d.h ^ 2 := by
  refine ⟨le_trans ?_ h.exit.turn, h.exit.frequency⟩
  unfold Rigging.turn
  payfund [h.pitch, h.δ_range]

lemma span_pos : 0 < d.span := by payfund [span_range h, h.pitch, h.δ_range]

lemma patch_size : 0 < window d ∧ window d ≤ d.span / 10 := by
  constructor
  · payfund [h.pitch]
  · payfund [span_range h, h.pitch, h.δ_range]

lemma sequence (m : ℝ) : lo d m ≤ hi d m := by
  unfold lo hi
  linarith [span_pos h]

lemma nearest_page (z : ℝ) :
    z ∈ Icc (lo d (nearest d z)) (hi d (nearest d z)) := by
  have hr := abs_sub_round (z / d.span)
  have hr' := mul_le_mul_of_nonneg_right hr (abs_nonneg d.span)
  rw [← abs_mul, abs_of_pos (span_pos h), sub_mul, div_mul_cancel₀ _ (span_pos h).ne'] at hr'
  rw [lo, hi, ← Real.closedBall_eq_Icc, Metric.mem_closedBall]
  rwa [one_div_mul_eq_div] at hr'

lemma on_page (hm : Mark d m) (hz : z ∈ Icc (lo d m) (hi d m)) : Here d m z := by
  rw [lo, hi, ← Real.closedBall_eq_Icc, Metric.mem_closedBall, Real.dist_eq] at hz
  exact ⟨hm, hz.trans_lt (by linarith only [span_pos h])⟩

lemma at_nearest (z : ℝ) : Here d (nearest d z) z :=
  on_page h ⟨_, rfl⟩ (nearest_page h z)

lemma overlap {m'} (hm : Here d m z) (h' : Here d m' z)
    (hw : |z - m| ≤ window d) : m = m' := by
  have few : |z - m'| + |z - m| < |d.span| :=
    (add_lt_add_of_lt_of_le h'.2 hw).trans_le
      (le_trans (by linarith only [patch_size h]) (le_abs_self d.span))
  obtain ⟨j, rfl⟩ := hm.1
  obtain ⟨k, rfl⟩ := h'.1
  suffices j = k by rw [this]
  by_contra hn
  have e : z - k * d.span = z - j * d.span + d.span * ↑(j - k) := by push_cast; ring
  apply few.not_ge
  rw [e]
  exact le_abs_shift_add_abs _ _ (sub_ne_zero.mpr hn)

/-! ### The reference point in a room -/

def axis (d : Rigging) (b : Bool) (z : ℝ) : R3 :=
  put (hor (d.n.U.w • Twin.location b)) z

/-- Horizontal port-model coordinate (before tilt) at that point. -/
def place (d : Rigging) (b : Bool) (z : ℝ) : R2 :=
  hor (d.wind (axis d b z))

def slipX (d : Rigging) (b : Bool) (z : ℝ) :=
  d.n.U.w * Twin.location b 0 - place d b z 0

variable {b : Bool} {x : R3}

omit h in
lemma axis_smooth : ContDiff ℝ ∞ (axis d b) :=
  contDiff_put.comp (contDiff_const.prodMk contDiff_id)

lemma axis_room : axis d b z ∈ room d b := by
  rw [room_iff]
  simp [axis, inv_mul_cancel_left₀ (width_U h).1.ne']

lemma axis_dom : axis d b z ∈ d.U.dom := room_dom h (axis_room h)

omit h in
lemma axis_period : axis d b (z + d.U.per) = axis d b z + d.U.per • ez :=
  put_add_right ..

lemma place_period : place d b (z + d.U.per) = place d b z := by
  rw [place, axis_period]
  exact h.exit.maps.periodic _

lemma slip_period : slipX d b (z + d.U.per) = slipX d b z := by
  rw [slipX, slipX, place_period h]

lemma align (hx : x ∈ room d b) :
    d.wind x = d.wind (axis d b (x 2)) + (x - axis d b (x 2)) :=
  h.exit.maps.shift room_convex (room_dom h) (axis_room h) hx rfl

lemma width_room (hx : x ∈ room d b) :
    ‖x - axis d b (x 2)‖ ≤ d.p.tierBudget 220110 := by
  have step {u v : ℝ} (hu : |d.n.U.w⁻¹ * u - v| ≤ 1) :
      |u - d.n.U.w * v| ≤ d.p.tierBudget 220100 := by
    rw [← mul_inv_cancel_left₀ (width_U h).1.ne' u, ← mul_sub, abs_mul]
    payfund [hu, width_U h]
  apply (norm_le_sum_coord _).trans
  simp [Fin.sum_univ_succ, axis]
  exact (add_le_add (step (room_iff.mp hx).1) (step (room_iff.mp hx).2)).trans (by payfund [])

/-! ### Straight window -/

/-- Port window height in Cartesian cells. -/
def Z (d : Rigging) (m z : ℝ) := d.Sc ^ 2 * (z - m)

lemma shallow (hw : |z - m| ≤ window d) :
    |d.h * Z d m z| ≤ 0.01 * d.port.δ := by
  rw [Z, abs_mul, abs_mul]
  payfund [hw, h.pitch, h.δ_range]

/-- Longitude of a mark corresponds to port longitude 0. -/
lemma per_mark (hm : Mark d m) :
    ∃ k : ℤ, d.h * (d.Sc ^ 2 * m) = k * d.port.δ := by
  obtain ⟨j, rfl⟩ := hm
  obtain ⟨k, hk⟩ := h.exit.per_step
  use j * k
  rw [hk]
  have e : d.h * (d.Sc ^ 2 * d.turn) = d.port.δ := by
    unfold Rigging.turn
    payfund [h.pitch, h.δ_range]
  rw [← e]
  push_cast
  ring

lemma pitch_pos : 0 < d.h := by payfund [h.pitch]

lemma tile_first (hx : x ∈ d.U.dom) : tile d x 0 = d.wind x 0 := by
  rw [tile, h.exit.place x hx, Port.cell]
  simp [h.port.first _ (h.wind_dome hx), inv_mul_cancel_left₀ (pitch_pos h).ne']

lemma slip_tile (hx : x ∈ room d b) :
    slipX d b (x 2) + tile d x 0 = x 0 := by
  rw [tile_first h (room_dom h hx), align h hx]
  simp [slipX, place, axis]
  abel

lemma tile_eq (hx : x ∈ d.U.dom) (hm : Mark d m) (hw : |x 2 - m| ≤ window d) :
    tile d x = !₂[d.wind x 0, d.wind x 1 + Z d m (x 2), Z d m (x 2)] := by
  let y := put (hor (d.h • d.wind x)) (d.h * Z d m (x 2))
  obtain ⟨k, hk⟩ := per_mark h hm
  have hr : d.port.chart.Rel y (d.h • d.wind x) := by
    refine ⟨k, ?_⟩
    unfold y
    rw [← put_add_right, show d.port.chart.per = d.port.δ from rfl, ← hk, Z,
      ← mul_add, ← mul_add, sub_add_cancel, ← h.exit.maps.third]
    exact (put_hor (d.h • d.wind x)).symm
  have ho := h.wind_dome hx
  have hy := (hr.mem_iff h.port.chart.dom_periodic).mpr ho
  have eq : d.port.cell (d.wind x) = d.port.place y :=
    h.port.chart.toIsChart.descends_F (mem_univ 0) hy ho hr
  rw [tile, h.exit.place x hx, eq, h.port.window y hy
    ((shallow h hw).trans (by payfund [h.δ_range]))]
  ext i
  fin_cases i <;> simp [y, mul_add, inv_mul_cancel_left₀ (pitch_pos h).ne']

lemma pan_tile (hx : x ∈ d.U.dom) (hm : Mark d m) (hw : |x 2 - m| ≤ window d) :
    ∀ᶠ u : R2 in 𝓝 0, x + put u 0 ∈ d.U.dom ∧
      tile d (x + put u 0) = tile d x + put u 0 := by
  filter_upwards [Bind.pan_leg h.exit.maps (h.chartU.chart.dom_open.mem_nhds hx)] with u ⟨hy, e⟩
  refine ⟨hy, ?_⟩
  rw [tile_eq h hy hm (by simpa), tile_eq h hx hm hw, e]
  ext i
  fin_cases i <;> simp
  rw [add_right_comm]

lemma tile_box (hx : x ∈ d.U.dom) (hm : Mark d m) (hw : |x 2 - m| ≤ window d)
    (i : Fin 3) : |d.h * tile d x i| ≤ 0.02 * d.port.δ := by
  rw [tile_eq h hx hm hw]
  have hor := h.exit.horizontal x hx
  fin_cases i
  · exact hor.1.trans (by payfund [h.δ_range])
  · change |d.h * (_ + _)| ≤ _
    rw [mul_add]
    exact (abs_add_le ..).trans ((add_le_add hor.2 (shallow h hw)).trans (by payfund [h.δ_range]))
  · exact (shallow h hw).trans (by payfund [h.δ_range])

lemma tile_high (hx : x ∈ room d false) :
    d.h * tile d x 0 ≤ 1.1 * d.port.e := by
  have hw := h.exit.room false x hx
  simp [Twin.location, -abs_mul] at hw
  rw [tile_first h (room_dom h hx)]
  exact (le_abs_self _).trans (hw.trans (by payfund [h.δ_range]))

/-! ### Berth

The canvas is the permitted region of requests in Cartesian port cells.
To berth there the whole unit neighborhood must fit deep inside U;
this holds at a room point thanks to fire-mask regularity at release.
See `seat` below for also docking in a data row.
-/

def Berth (d : Rigging) (x : R3) : Prop :=
  ∀ y, ‖y - x‖ ≤ 1 →
    d.h • y ∈ d.U.F release '' {z | 0.995 ≤ d.n.U.hot z}

def canvas (d : Rigging) :=
  {x : R3 | (∀ i, |d.h * x i| ≤ 0.02 * d.port.δ) ∧ InRow d.p dataRow 0.01 x ∧ Berth d x}

omit h in
lemma canvas_good (d : Rigging) :
    CanvasOK d.p d.port (canvas d) ∧ Dock d (canvas d) :=
  ⟨⟨fun _ hx => hx.1, fun _ hx => hx.2.1⟩, fun _ hx => hx.2.2⟩

lemma cell_scale :
    d.h⁻¹ / d.p.geo ≤ d.U.R release ∧ d.U.R release ≤ d.p.geo * d.h⁻¹ :=
  ⟨(div_le_iff₀' (by payfund [])).mpr h.timing.release_depth.2, h.timing.release_depth.1⟩

lemma rel_time : release ∈ Icc release d.s := left_mem_Icc.mpr h.rs

lemma scale_tile (x : R3) : d.h • tile d x = d.U.F release x :=
  smul_inv_smul₀ (pitch_pos h).ne' _

lemma berth (hx : x ∈ room d b) : Berth d (tile d x) := by
  have ht := rel_time h
  have hd := room_dom h hx
  intro y hy
  have close : ‖d.h • y - d.U.F release x‖ ≤ d.h := by
    rw [← scale_tile h, ← smul_sub, norm_smul]
    payfund [hy, pitch_pos h]
  have box : d.h • y ∈ perBox d.L := by
    apply ball_subset_perBox
    rw [Metric.mem_ball, dist_zero_right]
    apply (norm_le_norm_sub_add _ (d.U.F release x)).trans_lt
    payfund [close, h.chartU.near release ht x hd, h.length_lower, h.pitch]
  have lit := h.insertion.roomsU b _ hx
  have reach : 0.995 ≤ d.U.push d.L release d.n.U.hot (d.h • y) := by
    have hnear := h.chartU.fire_lipschitz ht (d.h • y) (d.U.F release x)
    rw [h.chartU.fire_F ht hd, lit] at hnear
    have hb := hnear.trans (show _ ≤ 0.005 by payfund [close, h.U_r, cell_scale h, h.pitch])
    linarith only [abs_le.mp hb]
  obtain ⟨z, hz⟩ := h.chartU.fire_label ((by norm_num : (0 : ℝ) < 0.995).trans_le reach)
  rw [h.chartU.fire_eq ht hz] at reach
  exact ⟨z, reach,
    ((h.chartU.fits.labelAt_of_mem ht box).mp hz).2.symm⟩

lemma Berth.inside {y : R3} (hx : Berth d x) (hy : ‖y - x‖ ≤ 1) :
    ∃ z ∈ d.U.dom, tile d z = y := by
  obtain ⟨z, hz, e⟩ := hx y hy
  exact ⟨z, h.chartU.hot _ ((by norm_num : (0 : ℝ) < 0.995).trans_le hz),
    by rw [tile, e, inv_smul_smul₀ (pitch_pos h).ne']⟩

end Pages

/-!
## Weights on marked pages

All scalar in longitude; ensure unit average readout on each page,
normalizing with area measured along the room axis. We must use
only the data rows. Automatic positive density in the straight
window, because of the port tilt.
-/

section Weights

open Purify

/-! ### Page weights

`row` measures in row spacing, with zero aligned on the data.
`charge` is signed area at full decoding amplification.
Send at `rate` so the product with `charge` has page average one
(along the axis).
-/

def row (d : Rigging) (b : Bool) (m z : ℝ) :=
  (place d b z 1 + Z d m z) / d.p.stripe - dataRow

def mask (d : Rigging) (b : Bool) (m z : ℝ) :=
  cutBall m (window d / 2) (window d) z *
    Weave.stripeMark (row d b m z) ^ 2

def charge (d : Rigging) (r : Ripple) (x : R3) :=
  d.p.a * d.q * r.area d x

/-- Page weight normalization. -/
def gain (d : Rigging) (r : Ripple) (b : Bool) (m : ℝ) :=
  d.span / ∫ z in lo d m..hi d m, charge d r (axis d b z) * mask d b m z

def rate (d : Rigging) (r : Ripple) (b : Bool) (m z : ℝ) :=
  gain d r b m * mask d b m z

/-- Cell unit vertically, in flat U labels. -/
def unit (d : Rigging) := (d.Sc ^ 2)⁻¹
attribute [trop_rule] unit.eq_1

/-! ### Window jet estimates -/

variable {d : Rigging} {r : Ripple} {b : Bool} {m z : ℝ}
variable (h : d.OK)
include h

lemma unit_pos : 0 < unit d := by payfund [h.pitch]

lemma place_smooth (k : ℕ) : ContDiff ℝ k (place d b) :=
  (hor.contDiff.comp (h.exit.maps.smooth.comp axis_smooth)).of_le (nat_le_infty k)

lemma coord_smooth (k : ℕ) (i : Fin 2) :
    ContDiff ℝ k (fun z => place d b z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (place_smooth (b := b) h k)

/-- Small slope in Z on a marked window — through all orders. -/
lemma drift (hm : Mark d m) (hw : |z - m| ≤ window d) (k : ℕ) (i : Fin 2) :
    jetSeminorm k 2 (unit d) (fun t => place d b t i) z ≤ d.p.P⁻¹ := by
  have raw : jetSeminorm k 2 (unit d) (fun t => place d b (z + t)) 0 ≤ d.p.P⁻¹ := by
    obtain ⟨j, rfl⟩ := hm
    simp only [place, axis, put_add_right]
    exact h.exit.marked k b _ (axis_room h) j (hw.trans (by payfund [h.pitch]))
  rw [jetSeminorm_shift, add_zero] at raw
  apply (jetSeminorm_map (EuclideanSpace.proj i) (place_smooth (b := b) h k).contDiffAt).trans
  exact (mul_le_of_le_one_left jetSeminorm_nonneg (norm_euc_proj_le i)).trans raw

lemma slip_phase (hm : Mark d m) (hw : |z - m| ≤ window d) (k : ℕ)
    {a} (ha : |a| ≤ d.p.tierBudget 170000) :
    JetBoundAt k 2 (unit d) (fun t => phase a (slipX d b t)) z 3 := by
  have hh := (coord_smooth (b := b) h k 0).contDiffAt (x := z)
  refine phase_jet (contDiffAt_const.sub hh) ?_
  unfold slipX
  rw [jetSeminorm_const_sub hh]
  payfund [ha, drift (b := b) h hm hw k 0]

lemma row_jet (hm : Mark d m) (hw : |z - m| ≤ window d) (k : ℕ) :
    JetBoundAt k 2 (unit d) (fun t => Weave.stripeMark (row d b m t)) z 1e9 := by
  have lin : jetSeminorm k 2 (unit d) (Z d m) z ≤ 1 := by
    change jetSeminorm _ _ _ (fun t => d.Sc ^ 2 • (t - m)) _ ≤ _
    have hi : ContDiffAt ℝ k (fun t => t) z := contDiffAt_id
    rw [jetSeminorm_const_smul _ (hi.sub contDiffAt_const), jetSeminorm_sub_const hi]
    apply (mul_le_mul_of_nonneg_left (jetSeminorm_id_le (unit_pos h).le) (norm_nonneg _)).trans
    payfund [h.pitch]
  have hd := (coord_smooth (b := b) h k 1).contDiffAt (x := z)
  have hz : ContDiffAt ℝ k (Z d m) z := by unfold Z; fun_prop
  have hy := hd.add hz
  have hb := hy.const_smul d.p.stripe⁻¹
  simp only [row, div_eq_inv_mul, ← smul_eq_mul]
  apply JetBoundAt.comp' (Weave.mark_cloth k _) (hb.sub contDiffAt_const)
  rw [jetSeminorm_sub_const hb, jetSeminorm_const_smul _ hy]
  apply (mul_le_mul_of_nonneg_left ((jetSeminorm_add hd hz).trans
    (add_le_add (drift h hm hw k 1) lin)) (norm_nonneg _)).trans
  payfund []

lemma mask_cold (hw : ¬ |z - m| ≤ window d) : mask d b m =ᶠ[𝓝 z] 0 := by
  have wp := (patch_size h).1
  have hz : z ∉ Metric.closedBall m (window d) := hw
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.eventually_mem hz] with t ht
  exact mul_eq_zero_of_left (cutBall_zero (half_pos wp).le (half_lt_self wp) (le_of_not_ge ht)) _

omit h in
lemma mask_nonneg : 0 ≤ mask d b m z := mul_nonneg cutBall_nonneg (sq_nonneg _)

lemma mask_jet (hm : Mark d m) (k : ℕ) :
    JetBoundAt k 2 (unit d) (mask d b m) z (36 * (1e9) ^ 2) := by
  have wp := (patch_size h).1
  by_cases hw : |z - m| ≤ window d
  · refine JetBoundAt.mul ((jetAt_cutBall (half_pos wp).le (half_lt_self wp)).shrink ?_)
      ((row_jet h hm hw k).pow 2)
    rw [sub_half]
    payfund [h.pitch]
  exact (JetBoundAt.zero.weaken (by norm_num)).congr (mask_cold h hw)

lemma mask_cont (hm : Mark d m) : Continuous (mask d b m) :=
  continuous_iff_continuousAt.mpr fun _ => (mask_jet h hm 1).smooth.continuousAt

/-! ### Positive density

A stripe mark has bounded primitive after subtracting 1. Its
square is nonnegative and after composing with the tilted row
coordinate (slope ≈ 1 up to rescaling), still contributes on average.
-/

/-- A proxy primitive on the inner window. Close to z/2, with
derivative dominated by the squared row mark; see `square`. -/
def witness (d : Rigging) (b : Bool) (m z : ℝ) :=
  z / 2 + (unit d * d.p.stripe) * Weave.saw (row d b m z)

def tilt (d : Rigging) (b : Bool) (z : ℝ) :=
  unit d * deriv (fun t => place d b t 1) z

lemma tilt_small (hm : Mark d m) (hw : |z - m| ≤ window d) :
    |tilt d b z| ≤ 0.1 := by
  have hu := (unit_pos h).le
  rw [tilt, abs_mul, abs_of_nonneg hu]
  apply le_trans _ (by payfund [] : d.p.P⁻¹ ≤ 0.1)
  simpa [jetSeminorm_eq_sum, norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv,
    max_eq_right hu] using drift (b := b) h hm hw 1 1

lemma witness_deriv :
    HasDerivAt (witness d b m)
      (1 / 2 + deriv Weave.saw (row d b m z) * (1 + tilt d b z)) z := by
  have hz : HasDerivAt (Z d m) (d.Sc ^ 2) z := by
    simpa only [mul_one] using! ((hasDerivAt_id' z).sub_const m).const_mul (d.Sc ^ 2)
  have hc := (coord_smooth (b := b) h 1 1).differentiable (by simp)
  have hr : HasDerivAt (row d b m) _ z :=
    (((hc z).hasDerivAt.add hz).div_const d.p.stripe).sub_const _
  have chain := (Weave.saw_cloth.diff _).hasDerivAt.comp z hr
  apply ((hasDerivAt_id' z).div_const 2).add
  apply (chain.const_mul (unit d * d.p.stripe)).congr_deriv
  have hs : 0 < d.p.stripe := by payfund []
  have hn : 0 < d.Sc := by payfund [h.pitch]
  unfold tilt unit
  field_simp
  ring

omit h in
private lemma square {e : ℝ} (he : |e| ≤ 0.1) (x : ℝ) :
    1 / 2 + x * (1 + e) ≤ (x + 1) ^ 2 := by
  obtain ⟨l, r⟩ := abs_le.mp he
  nlinarith [sq_nonneg (x + (1 - e) / 2)]

lemma near_half :
    |witness d b m z - z / 2| ≤ 0.01 * window d := by
  rw [witness, add_sub_cancel_left, abs_mul]
  payfund [h.pitch, (Weave.saw_cloth 0 (row d b m z)).norm_le]

lemma density (hm : Mark d m) :
    window d / 4 ≤ ∫ z in lo d m..hi d m, mask d b m z := by
  let l := m - window d / 2
  let r := m + window d / 2
  have narrow : window d / 2 ≤ d.span / 2 := by linarith only [patch_size h]
  have el : lo d m ≤ l := sub_le_sub_left narrow m
  have er : r ≤ hi d m := add_le_add le_rfl narrow
  have wp := (patch_size h).1
  have lr : l ≤ r := by unfold l r; linarith only [wp]
  have hc := mask_cont (b := b) h hm
  have gap : window d / 4 ≤ witness d b m r - witness d b m l := by
    have left := (abs_le.mp (near_half h (b := b) (m := m) (z := l))).2
    have right := (abs_le.mp (near_half h (b := b) (m := m) (z := r))).1
    linarith only [left, right, wp, show r - l = window d by unfold r l; ring]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval el lr er
    (Eventually.of_forall (fun _ => mask_nonneg)) (hc.intervalIntegrable ..))
  refine gap.trans (intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le lr
    (fun _ _ => (witness_deriv h).continuousAt.continuousWithinAt)
    (fun _ _ => (witness_deriv h).hasDerivWithinAt) hc.integrableOn_Icc (fun z hz => ?_))
  have hw : |z - m| ≤ window d / 2 := by
    rw [← Real.dist_eq, ← Metric.mem_closedBall, Real.closedBall_eq_Icc]
    exact Ioo_subset_Icc_self hz
  rw [mask, cutBall_one (half_lt_self wp) hw, one_mul]
  exact square (tilt_small h hm (hw.trans (half_lt_self wp).le)) _

/-! ### Rate support and periodicity -/

lemma rate_cold (hw : ¬ |z - m| ≤ window d) : rate d r b m =ᶠ[𝓝 z] 0 :=
  (mask_cold (b := b) h hw).mono fun z e => by simp [rate, e]

lemma rate_support (hn : rate d r b m z ≠ 0) : |z - m| ≤ window d :=
  by_contradiction fun hw => hn (rate_cold h hw).self_of_nhds

/-- Row occupancy transfers from axis to whole room, since
row spacing dwarfs room width. -/
lemma seat {x : R3} (hx : x ∈ room d b) (hm : Mark d m)
    (hn : rate d r b m (x 2) ≠ 0) :
    tile d x ∈ canvas d := by
  have hw := rate_support h hn
  have hd := room_dom h hx
  have hs : Weave.stripeMark (row d b m (x 2)) ≠ 0 :=
    fun he => hn (by rw [rate, mask, he]; simp)
  obtain ⟨j, hj⟩ := Weave.mark_loc hs
  refine ⟨tile_box h hd hm hw, ⟨j, ?_⟩, berth h hx⟩
  let y := x - axis d b (x 2)
  have e : tile d x 1 / d.p.stripe - j - dataRow =
      (-↑j + row d b m (x 2)) + y 1 / d.p.stripe := by
    rw [tile_eq h hd hm hw, align h hx]
    change ((d.wind _ 1 + y 1) + _) / _ - _ - _ =
      (-↑j + ((d.wind (axis d b (x 2)) 1 + _) / _ - dataRow)) + _
    ring
  rw [e]
  have off : |y 1 / d.p.stripe| ≤ 0.001 := by
    rw [abs_div]
    payfund [(PiLp.norm_apply_le y 1).trans (width_room h hx)]
  exact (abs_add_le ..).trans ((add_le_add hj off).trans (by norm_num))

lemma charge_period :
    charge d r (axis d b (z + d.U.per)) = charge d r (axis d b z) := by
  have hr : d.U.Rel (axis d b z) (axis d b (z + d.U.per)) := ⟨1, by simp [axis_period]⟩
  rw [charge, r.descends_area h (axis_dom h) (axis_dom h) hr, charge]

lemma mask_period :
    mask d b (m + d.U.per) (z + d.U.per) = mask d b m z := by
  simp [mask, row, place_period h, Z, cutBall]

lemma gain_period : gain d r b (m + d.U.per) = gain d r b m := by
  have el : lo d (m + d.U.per) = lo d m + d.U.per := by unfold lo; abel
  have er : hi d (m + d.U.per) = hi d m + d.U.per := by unfold hi; abel
  rw [gain, el, er, ← intervalIntegral.integral_comp_add_right]
  simp_rw [charge_period h, mask_period h]
  rfl

lemma rate_period :
    rate d r b (m + d.U.per) (z + d.U.per) = rate d r b m z := by
  rw [rate, mask_period h, gain_period h, rate]

/-! ### Charge bounds -/

variable (good : r.GoodArea d)
include good

lemma charge_cont : ContinuousOn (charge d r) d.U.dom :=
  continuousOn_const.mul (good.continuous_area h)

lemma axis_charge_cont : Continuous (fun z => charge d r (axis d b z)) :=
  (charge_cont h good).comp_continuous axis_smooth.continuous (fun _ => axis_dom h)

lemma charge_bounds {x} (hx : x ∈ d.U.dom) :
    d.p.D ^ (-0.9999 : ℝ) ≤ charge d r x ∧ |charge d r x| ≤ d.p.D ^ (-1.001 : ℝ) := by
  unfold charge
  constructor
  · payfund [good.area x hx, h.q]
  · rw [abs_mul]
    payfund [good.size_area h hx, h.q]

lemma charge_axis {x} (hx : x ∈ room d b) :
    |charge d r x - charge d r (axis d b (x 2))| ≤ d.p.V ^ (-0.4 : ℝ) := by
  have seg := (room_convex.segment_subset (axis_room (z := x 2) h) hx).trans (room_dom h)
  let y := x - axis d b (x 2)
  have gap : Ripple.Weaves.gap d y ≤ d.p.V ^ (-0.41 : ℝ) := by
    rw [Ripple.Weaves.gap, show y 2 = 0 by simp [y, axis], abs_zero, zero_mul, add_zero]
    payfund [(norm_hor_le y).trans (width_room h hx)]
  rw [charge, charge, ← mul_sub, abs_mul]
  payfund [good.osc_area h seg, h.q, gap]

/-! ### Normalization -/

lemma denominator (hm : Mark d m) :
    d.p.D ^ (-0.9999 : ℝ) * (window d / 4) ≤
      ∫ z in lo d m..hi d m, charge d r (axis d b z) * mask d b m z := by
  have hc := mask_cont (b := b) h hm
  apply (mul_le_mul_of_nonneg_left (density (b := b) h hm) (by payfund [])).trans
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (sequence h m)
    ((continuous_const.mul hc).intervalIntegrable ..)
    (((axis_charge_cont h good).mul hc).intervalIntegrable ..)
    (fun z _ => mul_le_mul_of_nonneg_right (charge_bounds h good (axis_dom h)).1 mask_nonneg)

lemma normalize (hm : Mark d m) :
    ∫ z in lo d m..hi d m, charge d r (axis d b z) * rate d r b m z = d.span := by
  simp_rw [rate, mul_left_comm (charge d r _)]
  rw [intervalIntegral.integral_const_mul, gain, div_mul_cancel₀]
  payfund [denominator (b := b) h good hm, h.pitch]

lemma rate_jet (hm : Mark d m) (k : ℕ) :
    JetBoundAt k 2 (unit d) (rate d r b m) z (d.p.D ^ (0.999 : ℝ)) := by
  apply ((mask_jet h hm k).const_smul (gain d r b m)).weaken
  unfold gain
  payfund [denominator (b := b) h good hm, h.pitch, span_range h, h.δ_range]

lemma rate_cont (hm : Mark d m) : Continuous (rate d r b m) :=
  continuous_iff_continuousAt.mpr fun _ => (rate_jet h good hm 1).smooth.continuousAt

end Weights

end VorticityPreparation.LayerGeneration.Area.Static

end

end OAI.MathematicalPhysics.NavierStokes
