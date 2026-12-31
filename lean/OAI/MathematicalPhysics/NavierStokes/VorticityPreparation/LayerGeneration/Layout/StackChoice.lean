module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.Masks

/-! # Choosing stacks

Starting with the data body U (large body), think of building stacks
of windings. We'll need to go from U

* to the port (for the layer at release): depth ≈ $h^{-1}$;
* into a common cylinder (meeting a spectator body): depth ≈ Sc/q;
* then from there into a joint hold configuration:
  depth ≈ Sc, while the spectator goes from depth 1 to $q$.

Also the spectator in storage has its own preferred depth.
See Bank units (here $h$ will be the port cell size, $\mathrm{Sc}^2=h^{-3}$).

This file makes the choices, gets a special transfer estimate
at the port around marked turns, and studies placements for
data + spectator in the common cylinder and in joint windings.

## Winding counts

Get as close as needed to the target depths by Twin stacks alone.
Our counts fit in short-stack budgets.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

open Trop (Trigger)

namespace Venue
variable (v : Venue)

theorem exists_round {a b P : ℝ} (ha : 1 ≤ a) (hb : 1 < b) (hP : b ≤ P) :
    ∃ n : ℕ, Within P (b ^ n) a := by
  obtain ⟨n, h, h'⟩ := exists_nat_pow_near ha hb
  rw [pow_succ] at h'
  exact ⟨n, by bill [ha, hb, hP, h, h']⟩

/-- Choose stack count such that depth multiplies by approximately `a`. -/
def index (a : ℝ) (ha : 1 ≤ a) :=
  (exists_round ha (by bill []) v.twin_d.2).choose

@[scoped trop_rule] theorem index_good (a ha) :
    Trop.Trigger (v.d (v.index a ha)) (Within v.p.keel (v.d (v.index a ha)) a) :=
  (exists_round ha (by bill []) v.twin_d.2).choose_spec

abbrev storageCount := v.index v.p.Rt₀ (by bill [])
abbrev duet := v.index v.p.q₀ (by bill [])
abbrev portCount := v.index (v.p.h₀⁻¹ / v.U.r) (by bill [])
abbrev common := v.index (v.p.Sc₀ / v.p.q₀ / v.U.r) (by bill [])

/-- Square root of joint winding degree. -/
abbrev q := v.d v.duet

theorem counts : v.portCount ≤ v.common := v.d_strict.le_iff_le.mp (by bill [])

@[scoped trop_rule] theorem port_short : Trop.Trigger (v.α v.portCount) (v.Short v.portCount) :=
  v.short (by bill [])

@[scoped trop_rule] theorem common_short : Trop.Trigger (v.α v.common) (v.Short v.common) :=
  v.short (by bill [])

@[scoped trop_rule] theorem duet_short : Trop.Trigger (v.α v.duet) (v.Short v.duet) :=
  v.short (by bill [])

@[scoped trop_rule] theorem storage_short :
    Trop.Trigger (v.α v.storageCount) (v.Short v.storageCount) :=
  v.short (by bill [])

def depthAfter (i : ℕ) := v.U.r * v.d i
def sizeAfter (i : ℕ) := v.U.d * v.α i

attribute [scoped trop_rule] depthAfter.eq_1 sizeAfter.eq_1

/-! ## To the port

Crucial discretization: physical longitude scale of U labels is
$δ D^2$ (here $D=$ depth after winding, $δ=$ port size after resize).
Take port cell size exactly $h=(δ D^2)^{-1/2}$; volume preservation
then suggests that the horizontal scale is $h$. Indeed in cell units
U horizontal lengths are unchanged; U label longitude maps to port
longitude at rate $\mathrm{Sc}^2$ (`transfer_maps`).
-/

/-- Port: at portCount; a further resize by 256. The size there
is δ and determines h, at the same depth. -/
def port : Port :=
  let δ := v.sizeAfter v.portCount * 256
  ⟨δ, (δ ^ (0.5 : ℝ) * v.depthAfter v.portCount)⁻¹, v.purse.bends.choose.dilate δ⟩

@[scoped trop_rule] theorem port_size : v.port.δ = v.sizeAfter v.portCount * 256 := rfl
@[scoped trop_rule] theorem port_cell :
    v.port.h = (v.port.δ ^ (0.5 : ℝ) * v.depthAfter v.portCount)⁻¹ := rfl

theorem port_law : v.port.OK v.p ∧ Free v.port.bend (v.p.tierBudget 31000) :=
  port_ok v.purse.toCircular _ v.purse.bends.choose_spec.1 v.purse.bends.choose_spec.2
    _ rfl (by bill []) (by bill [])

/-- Resize and bend upon arrival at the port. -/
theorem canDock :
    ∃ F, Free F (v.p.tierBudget 32500) ∧
      ∀ x ∈ region, F 1 (v.sizeAfter v.portCount • volumeCoordinates x) =
        v.port.bend 1 (v.port.δ • volumeCoordinates (zoom 4096⁻¹ 1 x)) := by
  obtain ⟨F, h, e⟩ := v.purse.resizes 4 (by bill []) (v.sizeAfter v.portCount) (by bill [])
  refine ⟨_, (h.trans v.port_law.2).mono (by bill []), fun x hx => ?_⟩
  rw [Motion.trans_apply, e _ hx, v.port_size]; norm_num

def dock := v.canDock.choose

theorem dock_free : Free v.dock (v.p.tierBudget 32500) := v.canDock.choose_spec.1

def reach (i : ℕ) := v.w.spine i ∘ v.U.model

theorem reach_lon (i x) :
    v.reach i x 2 = v.depthAfter i ^ 2 * x 2 := by
  rw [reach, Function.comp_apply, (v.triangular i).third, Flat.model, third_zoom]
  unfold depthAfter
  ring

def transfer :=
  zoom (v.port.e / v.port.h) v.port.period ∘ v.reach v.portCount

theorem transfer_maps : Rigging.Maps v.U v.transfer (v.port.Sc ^ 2) :=
  v.maps v.shapeU (Subset.refl _) v.portCount (v.port.e / v.port.h) v.port.period
    (v.port.Sc ^ 2) (by bill []) (by bill [])

theorem transfer_jet (k x) (hx : x ∈ v.U.dom) :
    jetSeminorm k 2 v.p.geo⁻¹
      (fun y => v.transfer (x + zoom 1 (v.port.Sc ^ 2)⁻¹ y)) 0 ≤ v.p.geo := by
  apply Rate.high
  exact (((v.profileBase v.port_short).label_rate (B := v.U) (m := v.port.h)
    (v.ward.zone_open.mem_nhds hx) (by bill [])).map _).weaken (by bill [])

theorem smul_zoom (a b c : ℝ) (x : R3) :
    c • zoom a b x = zoom (c * a) (c * b) x := by
  ext i; fin_cases i <;> simp [mul_assoc]

theorem physical (x) :
    v.port.h • v.transfer x = zoom v.port.e v.port.δ (v.reach v.portCount x) := by
  rw [transfer, Function.comp_apply, smul_zoom, show v.port.h * _ = v.port.e by bill [],
    show v.port.h * _ = v.port.δ by bill []]

theorem reach_port_pos : 0 < v.portCount := v.d_strict.lt_iff_lt.mp (by bill [])

theorem transfer_horizontal {x} (hx : x ∈ v.U.dom) :
    v.port.h • v.transfer x ∈ ctube (5 * v.port.e) (5 * v.port.e) := by
  have g : v.reach v.portCount x ∈ v.w.heart :=
    (v.ward.spine _).heart v.reach_port_pos hx
  obtain ⟨_, ⟨l, r⟩, b⟩ := g
  rw [v.physical]
  constructor
  · rw [zoom_0, abs_mul, abs_of_pos (by bill [] : 0 < v.port.e), mul_comm 5]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨(by norm_num : (-5 : ℝ) ≤ -0.32).trans l, r.trans (by norm_num)⟩) (by bill [])
  · rw [zoom_1, abs_mul]; bill [b]

theorem transfer_room (b) {x} (hx : x ∈ v.U.room b) :
    |v.port.h * v.transfer x 0 - Twin.location b 0 * v.port.e| ≤ 0.4 * v.port.e := by
  have r : |v.reach v.portCount x 0 - Twin.location b 0| ≤ 0.4 :=
    le_trans (v.room b hx v.reach_port_pos).1 (by norm_num)
  change |(v.port.h • v.transfer x) 0 - _| ≤ _
  rw [v.physical, zoom_0, mul_comm, ← sub_mul, abs_mul, abs_of_pos (by bill [] : 0 < v.port.e)]
  exact mul_le_mul_of_nonneg_right r (by bill [])

theorem transfer_place {x} (hx : x ∈ v.U.dom) :
    v.dock 1 (v.roll v.U.d v.portCount (v.U.place x)) = v.port.cell (v.transfer x) := by
  have g := v.zone ((v.ward.spine v.portCount).image hx)
  rw [Flat.place, v.roll_placed (by bill []) _ hx]
  change v.dock 1 (v.sizeAfter _ • volumeCoordinates (v.reach v.portCount x)) = _
  rw [dock, v.canDock.choose_spec.2 (v.reach v.portCount x) g, Port.cell, Port.place, v.physical]
  rw [smul_zoom, show v.port.δ⁻¹ * _ = 4096⁻¹ by bill [], inv_mul_cancel₀ (by bill [])]

/-! ### Marked turns

In either data room:

* At an intermediate depth, mark when passing zero longitude.
* Around each mark all remaining windings are *straight*
  (via Ward's special behavior around longitude zero, on
  neighborhoods determined by winding degrees).
  This includes a whole band on the final-turn scale.
* Enough remaining windings means data longitude slope
  is then dead tiny, with all-order derivative estimates.
  Namely, on a cell, charge the incoming derivative bounds
  at that intermediate depth and then contract horizontally
  by the whole final segment (`transfer_mark`).
-/

/-- Split off a final segment of the port winding, so its transverse
contraction is smaller than the budget for marked errors. -/
abbrev finalCount := v.index (v.p.tierBudget 170500) (by bill [])

def seam := v.portCount - v.finalCount

theorem seam_add : v.seam + v.finalCount = v.portCount :=
  Nat.sub_add_cancel (v.d_strict.le_iff_le.mp (by bill []))

@[scoped trop_rule] theorem seam_d :
    Trop.Trigger (v.d v.seam) (v.d v.portCount = v.d v.seam * v.d v.finalCount) :=
  by simpa only [v.seam_add] using v.d_add v.seam v.finalCount

@[scoped trop_rule] theorem seam_short : Trop.Trigger (v.α v.seam) (v.Short v.seam) :=
  v.short (by bill [])

theorem seam_pos : 0 < v.seam := v.d_strict.lt_iff_lt.mp (by bill [])

def span := ((v.depthAfter v.seam) ^ 2)⁻¹

attribute [scoped trop_rule] span.eq_1

theorem peri : ∃ k : ℕ, v.U.per = k * v.span := by
  obtain ⟨k, hk⟩ := v.d_integral v.seam
  exact ⟨k, by bill [hk]⟩

theorem per_step : ∃ k : ℕ, v.span = k * (v.port.period / v.port.Sc ^ 2) := by
  obtain ⟨k, hk⟩ := v.d_integral v.finalCount
  exact ⟨k, by bill [hk]⟩

theorem mark_rule {n} (b) (y : R3) (j : ℤ)
    (hy : y - Twin.location b ∈ ctube 1 1)
    (hz : |v.d n ^ 2 * (y 2 - j)| ≤ 1 / v.fee) :
    hor (v.w.spine n y) =
      hor (Twin.location b) + v.β n • hor (y - Twin.location b) := by
  let z := y - Twin.location b - period j
  have zt := (add_period_mem_ctube j (p := z)).mp (by simpa [z])
  have zl : z 2 = y 2 - j := by cases b <;> simp [z, Twin.location]
  have zz : Twin.location b + z + period j = y := by unfold z; abel
  conv_lhs => rw [← zz, (v.ward.spine n).shift,
    v.ward.spine_mark v.twin b zt (by rwa [v.d_pow, zl])]
  have h := hor_put 0 (j : ℝ)
  change hor (period j) = 0 at h
  rw [map_add, map_smul, h, smul_zero, add_zero, map_add]
  rw [← Resonance.diag_apply]
  change _ + hor (zoom (v.β n) _ z) = _
  rw [hor_zoom, map_sub, h, sub_zero]

theorem port_mark (b) {x} (hx : x ∈ v.U.room b)
    (j : ℤ) (hz : |v.d v.finalCount ^ 2 * (v.depthAfter v.seam ^ 2 * x 2 - j)| ≤ 1 / v.fee) :
    hor (v.transfer x) = (v.port.e / v.port.h) •
      (hor (Twin.location b) + v.β v.finalCount • hor (v.reach v.seam x - Twin.location b)) := by
  have hp := v.ward.spine_add v.twin v.seam v.finalCount (v.room_zone b hx)
  rw [v.seam_add] at hp
  rw [transfer, Function.comp_apply, hor_zoom]
  change v.reach v.portCount x = v.w.spine v.finalCount (v.reach v.seam x) at hp
  rw [hp, v.mark_rule b _ j]
  · exact ctube_mono (by norm_num) (by norm_num) (v.room b hx v.seam_pos)
  · rwa [v.reach_lon]

theorem on_mark (j : ℤ) {a : ℝ}
    (ha : |a - j * v.span| ≤ v.port.h ^ 2 / v.p.tierBudget 31000) :
    ∀ᶠ b in 𝓝 a, |v.d v.finalCount ^ 2 * (v.depthAfter v.seam ^ 2 * b - j)| ≤ 1 / v.fee := by
  apply (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_id' a)).sub
    continuousAt_const)).abs.eventually (ge_mem_nhds ?_)
  have e : v.depthAfter v.seam ^ 2 * a - j = v.depthAfter v.seam ^ 2 * (a - j * v.span) := by
    rw [mul_sub, mul_comm (j : ℝ), ← mul_assoc,
      show v.depthAfter v.seam ^ 2 * v.span = 1 by bill [], one_mul]
  dsimp only [Pi.mul_apply, Pi.sub_apply]
  rw [e, abs_mul, abs_mul]
  bill [ha]

/-- Label longitudinal line, for maps and frames. -/
theorem line_input (x : R3) {r : ℝ} (hr : 0 < r) :
    Rate (fun z : ℝ => v.U.model (x + z • ez)) 0 r (v.U.r ^ 2 * r) := by
  have n : ‖v.U.model ez‖ = v.U.r ^ 2 := by
    rw [show v.U.model ez = v.U.r ^ 2 • ez by ext i; fin_cases i <;> simp [ez, Flat.model]]
    simp [norm_smul]
  simpa [n] using
    (Rate.clm (ContinuousLinearMap.toSpanSingleton ℝ (v.U.model ez)) 0 hr).const_add
      (v.U.model x)

theorem transfer_mark (b) {x} (hx : x ∈ v.U.room b) (j : ℤ)
    (ha : |x 2 - j * v.span| ≤ v.port.h ^ 2 / v.p.tierBudget 31000) :
    Rate (fun z : ℝ => hor (v.transfer (x + z • ez))) 0 (v.port.Sc ^ 2)⁻¹ v.p.P⁻¹ := by
  let φ (z : ℝ) := x + z • ez
  have s : Rate (v.reach v.seam ∘ φ) 0 (v.port.Sc ^ 2)⁻¹ v.port.h :=
    (v.line_input x (by bill [])).post
      (((v.profileBase v.seam_short).rate _).shrink (by bill []))
  have r := ((((s.add_const (-Twin.location b)).map hor).smul (v.β v.finalCount)).const_add
    (hor (Twin.location b))).smul (v.port.e / v.port.h)
  refine (r.weaken (by bill [norm_hor_le_one])).congr ?_
  have tc : Tendsto (fun z => φ z 2) (𝓝 0) (𝓝 (x 2)) := by
    have h : ContinuousAt (fun z => φ z 2) 0 := by unfold φ; fun_prop
    simpa [φ] using h.tendsto
  filter_upwards [tc.eventually (v.on_mark j ha)] with z hz
  have hr : φ z ∈ v.U.room b := by
    simpa [Flat.room, ctube, φ, Flat.model, -map_add] using hx
  exact v.port_mark b hr j hz

/-! ## To the joint hold

We go through two wind+resize steps:

* U → common cylinder. After winding, do an enormous resize
  for the room system, to allow data and spectator living
  separately in one room (data compressed into tiny width,
  spectator a thin box near one wave width $ε$).
* Common cylinder → joint hold, reusing the resize, now to
  ensure tiny metric distortion in wave units.

After resize: `grow` factor on overall size, `shrink` factor for
horizontal distance in model coordinates. Thus for each wind+resize
at count $i$, our profile in model coordinates is `mountMap i`.
-/

theorem resizing : ∃ n : ℕ, Within 4 ((4 : ℝ) ^ n) (v.p.tierBudget 31900) :=
  exists_round (by bill []) (by norm_num) le_rfl

def grow := (4 : ℝ) ^ v.resizing.choose
def shrink := ((8 : ℝ) ^ v.resizing.choose)⁻¹

@[scoped trop_rule] theorem grow_price :
    Trop.Trigger v.grow (Within 4 v.grow (v.p.tierBudget 31900)) := v.resizing.choose_spec

@[scoped trop_rule] theorem shrink_price :
    Trop.Trigger v.shrink (0 < v.shrink ∧ v.grow ^ 3 * v.shrink ^ 2 = 1) := by
  unfold shrink grow
  refine ⟨by positivity, ?_⟩
  rw [pow_right_comm, inv_pow, pow_right_comm (8 : ℝ)]
  norm_num

def width := v.sizeAfter v.common * v.grow
def stock (i : ℕ) := v.width * v.α i
def extent := v.stock v.duet * v.grow

def mountMap (i : ℕ) := zoom v.shrink 1 ∘ v.w.spine i
def contraction (i : ℕ) := v.β i * v.shrink

attribute [scoped trop_rule] width.eq_1 stock.eq_1 extent.eq_1 contraction.eq_1

theorem widthChoice :
    ∃ ε, Within 2 ε (v.p.tierBudget 31000)⁻¹ ∧ ∃ k : ℕ, v.q ^ 2 / (v.contraction v.duet * ε) = k := by
  let a := v.q ^ 2 / v.contraction v.duet
  have ha : 1 ≤ a := by unfold a; bill []
  obtain ⟨i, h⟩ := exists_round (by bill [ha] : 1 ≤ a * v.p.tierBudget 31000) one_lt_two le_rfl
  refine ⟨a / 2 ^ i, by bill [ha, h], 2 ^ i, ?_⟩
  push_cast
  bill [ha, h, show a = _ from rfl]

/-- Wave width in the common cylinder, model units.
Chosen to make a wave periodic even while adapted to the metric
after the joint stack. -/
def ε := v.widthChoice.choose

@[scoped trop_rule] theorem wave_cost : Trop.Trigger v.ε (Within 2 v.ε (v.p.tierBudget 31000)⁻¹) :=
  v.widthChoice.choose_spec.1

/-- After a winding, the resize. -/
structure Mount (a : ℝ) (i : ℕ) (b : ℝ) (F : Motion) : Prop where
  free : Free F (v.p.tierBudget 32400)
  place : ∀ x ∈ v.w.zone,
    F 1 (v.roll a i (a • volumeCoordinates x)) = b • volumeCoordinates (v.mountMap i x)

theorem canMount {a} {i} {b} (ha : 0 < a ∧ Within (v.p.tierBudget 32300) (a * v.α i) 1 ∧
    b = a * v.α i * v.grow) :
    ∃ F, v.Mount a i b F := by
  obtain ⟨F, h, e⟩ := v.purse.resizes v.resizing.choose
    (by bill [] : v.grow ≤ _) (a * v.α i) (by bill [ha])
  refine ⟨F, h, fun x hx => ?_⟩
  rw [v.roll_placed ha.1.ne' i hx, e _ (v.zone ((v.ward.spine i).image hx)), ha.2.2]
  rfl

theorem first_mount : ∃ F, v.Mount v.U.d v.common v.width F :=
  v.canMount (by bill [])

theorem second_mount : ∃ F, v.Mount v.width v.duet v.extent F :=
  v.canMount (by bill [])

def first := v.first_mount.choose
def second := v.second_mount.choose

theorem first_ok : v.Mount v.U.d v.common v.width v.first := v.first_mount.choose_spec
theorem second_ok : v.Mount v.width v.duet v.extent v.second := v.second_mount.choose_spec

theorem mount_profile {i} (hi : v.Short i) :
    Profile (v.mountMap i) v.w.zone (v.d i) (v.contraction i) (v.p.tierBudget 32100) := by
  have g := v.profile hi
  rw [← mul_one (v.d i)]
  exact (g.post (v.purse.profile_zoom (by bill [])) g.image).mono (by bill [])

theorem core {x} (hx : x ∈ ctube 1 1) : x ∈ v.w.zone :=
  v.room_zone false (by simpa [Twin.location])

theorem mount_tiny (i) {x} (hx : x ∈ v.w.zone) :
    v.mountMap i x ∈ ctube (10 * v.shrink) (10 * v.shrink) := by
  have h := v.zone ((v.ward.spine i).image hx)
  rw [mountMap, Function.comp_apply]
  constructor
  · rw [zoom_0, abs_mul]; bill [h.1]
  · rw [zoom_1, abs_mul]; bill [h.2]

theorem mount_maps (i) : MapsTo (v.mountMap i) v.w.zone v.w.zone :=
  fun _ hx => v.core (ctube_mono (by bill []) (by bill []) (v.mount_tiny i hx))

/-- After the resize the longitude slope is tiny. -/
theorem mount_slope {i} (hi : v.Short i) {x} (hx : x ∈ v.w.zone) :
    ‖slope (v.mountMap i) (v.d i) x‖ ≤ (v.p.tierBudget 31800)⁻¹ := by
  have p := v.profileBase hi
  have z : slope (zoom v.shrink 1) 1 (v.w.spine i x) = 0 := by
    simp [slope, sub_eq_zero]
    ext i; fin_cases i <;> simp [ez]
  rw [mountMap, ← mul_one (v.d i), p.slope_post
    (v.purse.profile_zoom (by bill [])).toProfileBase x (p.image hx), z, zero_add, norm_smul]
  bill [p.slope_norm x]

/-! ### The common cylinder -/

def hall : Flat := ⟨v.width, 1, v.w.warm⟩

def spec : Flat := Flat.mk v.width 1 (Mask.box (1.5 * v.ε) v.ε)

def depot : R3 := v.p.storage • unitVec 0

/-- World position of the spectator. -/
def stow (x : R3) := v.depot + v.spec.place x

@[scoped trop_rule] theorem hall_r : v.hall.r = 1 := rfl
@[scoped trop_rule] theorem hall_d : v.hall.d = v.width := rfl
@[scoped trop_rule] theorem spec_r : v.spec.r = 1 := rfl
@[scoped trop_rule] theorem spec_d : v.spec.d = v.width := rfl

private theorem aperture_bounds {x} (hx : x ∈ v.spec.D) :
    x 0 ∈ Icc (0.5 * v.ε) (2.5 * v.ε) ∧ x ∈ v.w.zone := by
  obtain ⟨a, b⟩ := Mask.of_box (by bill []) (show 0 < Mask.box _ _ x from hx).ne'
  obtain ⟨l, r⟩ := abs_le.mp a
  have l' : 0.5 * v.ε ≤ x 0 := by linarith only [l]
  have r' : x 0 ≤ 2.5 * v.ε := by linarith only [r]
  exact ⟨⟨l', r'⟩, v.core ⟨by bill [l', r'], b⟩⟩

theorem aisle {x} (hx : x ∈ v.spec.D) :
    x 0 ∈ Icc (0.5 * v.ε) (2.5 * v.ε) :=
  (v.aperture_bounds hx).1

theorem block : v.spec.D ⊆ v.w.zone := fun _ hx => (v.aperture_bounds hx).2

theorem spec_dom : v.spec.dom ⊆ v.hall.dom := fun _ hx => v.block hx

theorem spec_body : Body v.p v.spec :=
  ⟨le_rfl, by bill [], (Mask.isBox (by bill [])).mono (by bill []), v.block.trans v.zone⟩

theorem spec_hot (x) (hx : v.spec.model x 0 ∈ Icc v.ε (2 * v.ε))
    (hy : |v.spec.model x 1| ≤ 0.1) : v.spec.hot x = 1 := by
  apply hot_one
  have pos : 0 < v.ε := by bill []
  refine Mask.box_eq pos (abs_le.mpr ⟨?_, ?_⟩) (hy.trans (by norm_num))
  · linarith only [pos, hx.1]
  · linarith only [pos, hx.2]

theorem hall_shape : Shape v.hall := .of_ward v.ward (by bill []) (by bill []) rfl

/-- Data location in the common cylinder (model coordinates). -/
def seed := v.mountMap v.common ∘ v.U.model
theorem seed_maps : MapsTo v.seed v.U.dom v.w.zone := fun _ hx => v.mount_maps _ hx

/-- Placement at level i of the common winding. -/
def level (i : ℕ) (x : R3) := v.roll v.width i (v.width • volumeCoordinates x)

theorem level_eq (i) {x} (hx : x ∈ v.w.zone) :
    v.level i x = v.stock i • volumeCoordinates (v.w.spine i x) :=
  v.roll_placed (by bill []) i hx

theorem level_size {i} (hi : v.Short i) {x} (hx : x ∈ v.w.zone) :
    ‖v.level i x‖ ≤ v.p.tierBudget 32200 := by
  rw [v.level_eq i hx, norm_smul]
  bill [hi, v.purse.size _ (v.zone ((v.ward.spine i).image hx))]

theorem level_spec {i} (hi : v.Short i) :
    Price (v.level i ∘ v.spec.model) v.spec.dom (v.d i) (v.p.tierBudget 40000) := by
  rw [← one_mul (v.d i), ← v.spec_r]
  exact (((v.profile hi).price v.spec_body.shape v.purse.toCircular v.block
    (Q := v.p.tierBudget 33000) (v.stock i) (by bill [hi])).mono (by bill [])).congr
      v.spec_body.shape.open_dom fun _ hx => v.level_eq i (v.block hx)

theorem level_price {i} (hi : v.Short i) :
    v.Dual (v.level i ∘ v.seed) (v.depthAfter v.common * v.d i) (v.p.tierBudget 40000) := by
  rw [depthAfter, mul_assoc]
  have g := (v.mount_profile v.common_short).post (v.profile hi) (v.mount_maps _)
  exact (v.dual g (by bill []) (a := v.stock i) (by bill [hi])).congr
    fun _ hx => v.level_eq i (v.seed_maps hx)

theorem level_gap {i} (hi : v.Short i) {x y} (hx : x ∈ v.U.dom) (hy : y ∈ v.spec.dom) :
    (v.p.tierBudget 33000 * v.d i)⁻¹ ≤ dist (v.level i (v.seed x)) (v.level i (v.spec.model y)) := by
  have gx := v.seed_maps hx
  have gy := v.block hy
  have lower : v.ε / 4 ≤ dist (volumeCoordinates (v.seed x))
    (volumeCoordinates (v.spec.model y)) := by
    rw [dist_comm, dist_eq_norm_sub]
    apply le_trans _ (abs_entry _ 0)
    apply le_trans _ (le_abs_self _)
    change _ ≤ v.spec.model y 0 - v.seed x 0
    have h : |v.seed x 0| ≤ v.ε / 4 := le_trans (v.mount_tiny _ hx).1 (by bill [])
    linarith only [(v.aisle hy).1, (abs_le.mp h).2]
  rw [v.level_eq i gx, v.level_eq i gy, dist_smul₀]
  bill [hi, (v.profileBase hi).reverse _ _ gx gy, lower]

/-- Final placement on the common cylinder, after the second resize.
We use the forward formula to define it (we only need this placement on
the domain). -/
def finale (x) := v.extent • volumeCoordinates (v.mountMap v.duet x)

theorem finale_eq {x} (hx : x ∈ v.w.zone) :
    v.finale x = v.second 1 (v.level v.duet x) :=
  (v.second_ok.place _ hx).symm

/-- Hold chart. -/
def hallChart := v.hall.chart (fun _ => v.q) (fun _ => v.finale ∘ v.hall.model)

theorem hall_fits : ChartFits v.hallChart univ v.L := by
  let G := ((rollPlain v.t.M v.t.L v.duet).dilate v.width).trans v.second
  refine ⟨v.hall_shape.chart (fun _ _ => by bill []) continuousOn_const
    (G.freeze 1) (fun _ _ hx => v.finale_eq hx), by bill [], ?_⟩
  intro t _ x hx
  change ‖v.finale (v.hall.model x)‖ ≤ _
  rw [finale, norm_smul]
  bill [v.purse.size _ (v.zone (v.mount_maps v.duet (show v.hall.model x ∈ _ from hx)))]

end Venue

end VorticityPreparation.LayerGeneration.Layout

end

end OAI.MathematicalPhysics.NavierStokes
