module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Bills
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorMarkers
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorVacuum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClockAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeatherAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorChamber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice

/-!
# EXBand: common exterior chart estimates

Work in a typical epoch with markers, good vacuum recovery and
coarse geometry. Use powers of K (`coin` accordingly).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand

set_option autoImplicit false
noncomputable section

open Ep Cyl ER
open scoped Accelerate FastAdditive

@[expose] public section
open scoped Dominance Epoch Price VPrice

/-! ### Tilting the marker clocks -/

def tilted (f : X 4 → ℝ) (k t : ℝ) (x : X 4) := f x + k * (x 0 - t)

section
variable {f : X 4 → ℝ} {x v : X 4}

theorem tilted_reg (hf : CAt ⊤ f x) {k t : ℝ} : CAt ⊤ (tilted f k t) x := by
  apply hf.add
  fun_prop

theorem tilted_speed (hf : CAt ⊤ f x) (unit : v 0 = 1) {k t : ℝ} :
    fderiv ℝ (tilted f k t) x v = fderiv ℝ f x v + k := by
  let p : X 4 →L[ℝ] ℝ := .proj 0
  have der : HasFDerivAt (tilted f k t) (fderiv ℝ f x + k • p) x :=
    ((hf.diff le_top).hasFDerivAt).add ((p.hasFDerivAt.sub_const t).const_smul k)
  rw [der.fderiv]
  change _ + k * v 0 = _
  rw [unit, mul_one]
  rfl

theorem via_unit {g : Mat 4} (temp : Temporal g) (fut : Future g dtCov v) (nz : v ≠ 0) :
    ∃ (r : ℝ) (w : X 4), 0 < r ∧ w 0 = 1 ∧ Future g dtCov w ∧ v = r • w := by
  have pos := temp.coord_pos fut nz
  exact ⟨v 0, (v 0)⁻¹ • v, pos, inv_mul_cancel₀ pos.ne',
    fut.smul (inv_pos.mpr pos).le, (smul_inv_smul₀ pos.ne' v).symm⟩

end

/-! ### Chart geometry -/

epoch_bundle Air where
  markers := markersX
  post := postX_ord
  climate := Fill.climate
  vacuum := vacuumX
  scope := exists_scope

variable [Epoch]

/-- The gate, comfortably inside the safe zone and containing all
points that can feature materially in the solve. -/
def gate [Cur] (s : Side) := zoneX s 1.4 (macroX / 2)

def sky [Cur] (s : Side) : GField := tensor s.region.actual

theorem width_pos [Cur] : 0 < widthX := Real.rpow_pos_of_pos H.pos _

theorem width_mag : H.Mag (-υX) widthX := H.pow_mag _

def factor [Cur] (C : ℝ) : ℝ := C / rimDelta

/-- Pointwise chart controls; `close` allows marker speeds in the PDE metric. -/
structure Map [Cur] (C : ℝ) : Prop extends MarkerPointX C where
  one : 1 ≤ C
  delta_le : rimDelta ≤ 1
  width : widthX ≤ macroX / 100
  aperture : macroX ≤ 1/100
  temporal (s : Side) (x : X 4) : Temporal (sky s x)
  close (s : Side) (x : X 4) : x ∈ gate s → dist (sky s x) (station.G s x) ≤ widthX^12

open Set

omit [Epoch] in
theorem tail_le {x : X 4} (hx : x ∈ tube 1) : ‖X.tail x‖ ≤ 1 :=
  (norm_le_len _).trans hx

omit [Epoch] in
theorem space_near {x y : X 4} (hx : x ∈ tube 1) (d : dist y x ≤ 1) : ‖X.tail y‖ ≤ 2 := by
  have b : ‖X.tail y - X.tail x‖ ≤ 1 := by
    rw [← X.tail_sub]; exact (X.norm_tail_le _).trans d
  vprice [b, tail_le hx]

namespace Map
variable [Cur] {C : ℝ} (m : Map C)
include m

theorem positive : 0 < macroX := by price only [m.width, width_pos]

theorem narrow : widthX ≤ 0.001 := by price only [m.width, m.aperture]

theorem zone_width : widthX^4 ≤ widthX / 2 := by price only [m.narrow, width_pos]

theorem zone_post : widthX^4 ≤ macroX / 100 := by price only [m.width, m.zone_width]

theorem base : C ≤ factor C :=
  (le_div_self (by price only [m.one]) m.delta_pos m.delta_le)

theorem factor_one : 1 ≤ factor C := m.one.trans m.base

theorem post_factor (s : Side) (x y : X 4) :
    dist (postX s x) (postX s y) ≤ factor C * dist x y :=
  (m.post_dist ..).trans (mul_le_mul_of_nonneg_right m.base dist_nonneg)

theorem start_factor (s : Side) (x y : X 4) :
    dist (startX s x) (startX s y) ≤ factor C * dist x y :=
  m.start_dist ..

variable {s : Side} {x y : X 4}

theorem in_cylinder (hx : x ∈ tube 1) (d : dist y x ≤ 1)
    (lo : 0.15 ≤ startX s y) (hi : postX s y ≤ macroX) : y ∈ tube 1 :=
  (m.fits s y ((space_near hx d).trans Real.two_le_pi) lo
    (by price only [hi, m.aperture])).trans (by norm_num)

theorem transfer {a₁ a₂ b₁ b₂ r : ℝ} (hx : x ∈ zoneX s a₁ b₁)
    (d : factor C * dist y x ≤ r) (r1 : r ≤ 1) (al : 0.15 ≤ a₂) (bl : b₂ ≤ macroX)
    (a : a₂ + r ≤ a₁) (b : b₁ + r ≤ b₂) : y ∈ zoneX s a₂ b₂ := by
  have d1 : dist y x ≤ 1 := (le_mul_of_one_le_left dist_nonneg m.factor_one).trans (d.trans r1)
  have low : a₂ ≤ startX s y := by
    vprice [m.start_factor s y x, d, a, hx.2.1]
  have high : postX s y ≤ b₂ := by
    vprice [m.post_factor s y x, d, b, hx.2.2]
  exact ⟨m.in_cylinder hx.1 d1 (al.trans low) (high.trans bl), low, high⟩

theorem into_gate (hx : x ∈ zoneX s 1.5 (macroX/4)) (d : factor C * dist y x ≤ macroX/4) :
    y ∈ gate s := by
  apply m.transfer hx d <;> price only [m.aperture, m.positive]

theorem zone_center (hx : x ∈ zone s) : x ∈ zoneX s 1.5 (macroX/4) :=
  ⟨hx.1, (by norm_num : (1.5 : ℝ) ≤ 2).trans hx.2.1,
    hx.2.2.trans (by price only [m.zone_post, m.positive])⟩

theorem zone_gate (hx : x ∈ zone s) : x ∈ gate s :=
  m.into_gate (m.zone_center hx) (by rw [dist_self, mul_zero]; price only [m.positive])

theorem into_safe (hx : x ∈ gate s) (d : factor C * dist y x ≤ macroX/2) :
    y ∈ s.region.safe := by
  have h : y ∈ zoneX s 0.8 macroX := by
    apply m.transfer hx d <;> price only [m.aperture]
  cases s <;> exact h

theorem speed_sky (hx : x ∈ gate s) {v : X 4} (time : v 0 = 1)
    (fut : Future (sky s x) dtCov v) : SpeedX C s x v :=
  m.speed s x _ v hx.1 (m.close s x hx) (m.temporal _ _) time fut

end Map

variable [Air]

theorem aperture : Margin macroX := by
  obtain ⟨cv, h, pos⟩ := Air.climate.aperture
  refine ⟨pos.and (cv.eventually (ge_mem_nhds zero_lt_one)), ?_⟩
  dominance only [h]

theorem factor_mag {C : ℝ} (h : 1 ≤ C) : K.Mag 0 (factor C) := by
  have := H.const_mag (by price only [h] : C ≠ 0)
  unfold factor
  dominance only [this, Air.markers.delta]

variable [Ladder]

omit [Epoch] [Air] [Ladder] in
private lemma both {P : ℋ (Side → Prop)} (h : ∀ s : Side, Ev (P s)) : Ev (∀ s, P s) := by
  evt [h .inner, h .outer] with i o
  rintro (_ | _)
  · exact i
  · exact o

theorem map_exists : ∃ C : ℝ, 1 ≤ C ∧ Ev (Map C) := by
  obtain ⟨C, one, point⟩ := Air.markers.point
  obtain ⟨cv, h, pos⟩ := Air.climate.aperture
  have cap : Ev (macroX ≤ 1/100) := cv.eventually (ge_mem_nhds (by norm_num))
  have w : Ev (widthX ≤ macroX / 100) := by
    dominance only [width_mag, h, pos]
  have temp : Ev (∀ s x, Temporal (sky s x)) :=
    both fun s => (Air.climate.temper s.region).actual.temporal
  have close : Ev (∀ s x, x ∈ gate s → dist (sky s x) (station.G s x) ≤ widthX^12) := by
    exact both fun s => (EX.snug Air.climate s).mono fun h x hx =>
      h x hx.1 (le_trans (by norm_num) hx.2.1)
  have delta : Ev (rimDelta ≤ 1) := Air.markers.delta_cv.eventually (ge_mem_nhds zero_lt_one)
  refine ⟨C, one, ?_⟩
  evt [point, cap, w, delta, temp, close]
  exact ⟨point, one, delta, w, cap, temp, close⟩

variable (s : Side)

theorem gate_safe :
    ∃ δ : ℋ ℝ, Margin δ ∧ Ev (∀ x ∈ gate s, s.region.safeAt δ x) := by
  obtain ⟨C, one, h⟩ := map_exists
  refine ⟨macroX/2/factor C, ⟨?_, ?_⟩, ?_⟩
  · evt [h]
    price only [h.factor_one, h.positive, h.aperture]
  · dominance only [aperture.mag, factor_mag one]
  · evt [h]
    intro x hx y d
    exact h.into_safe hx ((le_div_iff₀' (by price only [h.factor_one])).mp d)

theorem gate_coeff : (View.of K (gate s)).Band 0 (coin 0) (coin 0) (coeff s) := by
  obtain ⟨δ, m, h⟩ := gate_safe s
  obtain ⟨S, c⟩ := Air.scope s.region δ m
  suffices (View.of K (gate s)).Band 0 coarse (100*coarse) (coeff s) from
    this.mono le_rfl (by price only) (by price only)
  rw [View.band_zero_of (by price only)]
  intro x hx
  have safe : Ev (s.region.safeAt (0.25*δ) x) := by
    evt [h, hx, m.pos] with h hx pos
    exact (h x hx).mono (by price only [pos])
  exact ((c.weather safe).wave_actual .red).sym

theorem vac_ball :
    Ev (∀ x ∈ zone s, Metric.closedBall x (K.val ^ (-s.region.soft)) ⊆ vacZoneX s) := by
  obtain ⟨C, one, h⟩ := map_exists
  have le : Ev (factor C * K.val ^ (-s.region.soft) ≤ widthX/2) := by
    have pos : Ev (0 < widthX) := Ev.all width_pos
    have gap : a * υX < s.region.soft := by
      unfold υX Region.soft Region.mesh Region.base
      cases s <;> dsimp [Side.region] <;> price only
    dominance only [factor_mag one, width_mag, pos, gap]
  evt [h, le]
  intro x hx y d
  have d' : factor C * dist y x ≤ widthX/2 :=
    (mul_le_mul_of_nonneg_left d (by price only [h.factor_one])).trans le
  apply h.transfer hx d' <;> price only [h.zone_width, h.width, h.aperture, h.positive]

omit [Ladder] in
theorem pde_global :
    Ev (COn ⊤ (coeff s) Set.univ ∧ PerX Δ (coeff s) ∧
      ∀ u : TenF, COn 2 u Set.univ →
        op s u = s.region.frozen.linF (gX s) u) := by
  have h := Air.climate.temper s.region
  evt [h.actual.smooth, h.actual.temporal, h.actual.periodic,
    h.aux.smooth, EX.region_per_data Air.climate s.region] with reg temp gp areg data
  refine ⟨fun x hx => Frozen.eWave_cAt ((reg x hx).of_le (WithTop.coe_le_coe.mpr le_top)) (temp x)
    (Frozen.data_cAt ((areg x hx).of_le (WithTop.coe_le_coe.mpr le_top))
      contDiffAt_const contDiffAt_const), ?_, ?_⟩
  · exact (EX.per_input data gp).map Inp.eCoeff
  · intro u hu
    rw [← EX.actual_eq s]
    funext x
    exact (Frozen.linF_eq_acc _ (temp x) (hu x trivial)).symm

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand
