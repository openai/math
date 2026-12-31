module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.BridgeTime
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Screw locking the raw frequencies on a private torus

Computational time, as for longitude, must preserve a fixed phase
lattice as the glider parameters and the lenses are adjusted. We have
already selected the physical longitude frequencies in `Round`.
Here we choose two target frequencies on a fixed lattice for computational
time. For *any* choice of the physical detunings (`RawVac.Phase`),
there is a nearly identity time screw realizing them.
This file: the interpolation formulas and elementary estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc

variable [Request] [Design] [Block] [Radii.Spec] [Ridge]

def target (j : Center) (i : Hand) : K := (axial j i * -Atlas.omega i).floor
theorem target_int (j : Center) (i : Hand) : IntK (target j i) := IntK.floor _

/-- Target temporal frequency relative to axial. -/
def endRate (j : Center) (i : Hand) : K := target j i / axial j i

/-- Physical temporal frequency relative to axial, so that
`axial j i * rate δ i` is `RawVac.freq j δ i`. -/
def rate (δ : KV 2) (i : Hand) : K :=
  -(1 + hZ ^ 2 * δ i) * Atlas.omega i + hZ ^ 2 * δ i * Atlas.omega i.rev

def cog (j : Center) (δ : KV 2) : Screw K :=
  let a := (endRate j 0 - endRate j 1) / (rate δ 0 - rate δ 1)
  ⟨a, endRate j 0 - a * rate δ 0⟩

omit [Radii.Spec] [Ridge] in
private lemma angle_price (i : Hand) : Price 0 (Atlas.omega i) := by
  fin_cases i
  · exact Atlas.omega_zero_sh.price
  · exact Atlas.omega_one_sh.price

variable {δ δ' : KV 2}

omit [Radii.Spec] [Ridge] in
lemma rate_lip {p : ℝ} (e : Price p (δ - δ')) (i : Hand) :
    Price (2 * hVal + p) (rate δ i - rate δ' i) := by
  have h : Price (2 * hVal) (hZ ^ 2) := by
    rw [sq, two_mul]; exact (Price.mon _).mul (Price.mon _)
  have f := (h.mul (e.apply i)).mul ((angle_price i.rev).sub (angle_price i))
  rw [add_zero, Pi.sub_apply] at f
  convert f using 1
  unfold rate
  karith

omit [Radii.Spec] [Ridge] in
lemma rate_error (h : Price 0 δ) (i : Hand) :
    Price (2 * hVal) (rate δ i - -Atlas.omega i) := by
  simpa [rate] using rate_lip (show Price 0 (δ - 0) by simpa) i

omit [Radii.Spec] [Ridge] in
private lemma pos : 0 < 2 * hVal := mul_pos (by norm_num) hVal_pos

omit [Radii.Spec] [Ridge] in
lemma rate_price (h : Price 0 δ) (i : Hand) : Price 0 (rate δ i) := by
  rw [← sub_add_cancel (rate δ i) (-Atlas.omega i)]
  exact ((rate_error h i).mono pos.le).add (angle_price i).neg

omit [Radii.Spec] [Ridge] in
lemma gap_low (h : Price 0 δ) : Low 0 (rate δ 0 - rate δ 1) := by
  have g : Low 0 (-Atlas.omega 0 - -Atlas.omega 1) :=
    (Atlas.omega_zero_sh.neg.sub Atlas.omega_one_sh.neg).low
      (by karith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)])
  convert g.add (((rate_error h 0).sub (rate_error h 1)).high pos) using 1
  karith

variable [Ridge.Valid] (j : Center)

lemma endRate_error (i : Hand) : Price (2 * hVal) (endRate j i - -Atlas.omega i) := by
  have aux (x : K) : Price 0 (x.floor - x) := by
    apply Price.one.of_abs_le
    rw [abs_one, abs_le]
    constructor
    · karith [x.lt_floor_add_one]
    · karith [x.floor_le]
  have e : 2 * hVal ≤ 0 - nVal := by
    unfold nVal rVal DVal
    karith [εVal_pos, ℓVal_neg]
  unfold endRate target
  convert ((aux (axial j i * -Atlas.omega i)).div (axial_exact j i).low).mono e using 1
  rw [sub_div, mul_div_cancel_left₀ _ (axial_pos j i).ne']

private lemma terminal (h : Price 0 δ) (i : Hand) :
    Price (2 * hVal) (endRate j i - rate δ i) := by
  convert (endRate_error j i).sub (rate_error h i) using 1
  karith

omit [Ridge.Valid] in
private lemma cog_slope (h : Price 0 δ) :
    (cog j δ).a * (rate δ 0 - rate δ 1) = endRate j 0 - endRate j 1 :=
  div_mul_cancel₀ _ (gap_low h).ne_zero

omit [Ridge.Valid] in
private lemma cog_base (δ : KV 2) :
    (cog j δ).b = endRate j 0 - (cog j δ).a * rate δ 0 := rfl

theorem cog_freq (h : Price 0 δ) (i : Hand) :
    (cog j δ).freq (axial j i * rate δ i) (axial j i) = target j i := by
  have e : (cog j δ).a * rate δ i + (cog j δ).b = endRate j i := by
    rw [cog_base]
    fin_cases i
    · simp
    · change (cog j δ).a * rate δ 1 + _ = endRate j 1
      karith [cog_slope j h]
  rw [Screw.freq, mul_comm (axial j i), ← mul_assoc, ← add_mul, e]
  exact div_mul_cancel₀ _ (axial_pos j i).ne'

theorem cog_close (h : Price 0 δ) : Screw.Close (2 * hVal) (cog j δ) 1 := by
  have ha : Price (2 * hVal) ((cog j δ).a - 1) := by
    have f := ((terminal j h 0).sub (terminal j h 1)).div (gap_low h)
    rw [sub_zero] at f
    convert f using 1
    rw [eq_div_iff (gap_low h).ne_zero]
    karith [cog_slope j h]
  refine ⟨ha, ?_⟩
  have e := ha.mul (rate_price h 0)
  rw [add_zero] at e
  rw [Screw.one_b, cog_base]
  convert (terminal j h 0).sub e using 1
  karith

lemma cog_sh (h : Price 0 δ) :
    Shadows (cog j δ).a 1 ∧ Shadows (cog j δ).b 0 := by
  obtain ⟨ha,hb⟩ := cog_close j h
  rw [Screw.one_a] at ha
  rw [Screw.one_b, sub_zero] at hb
  refine ⟨?_, (hb.high pos).shadows⟩
  simpa using ((ha.high pos).shadows.add .one)

lemma cog_mild (h : Price 0 δ) : Screw.Mild (cog j δ) :=
  ⟨(cog_sh j h).1.exactPrice one_ne_zero, (cog_sh j h).2.price⟩

theorem cog_lip (h : Price 0 δ) (h' : Price 0 δ') {p : ℝ} (e : Price p (δ - δ')) :
    Screw.Close (2 * hVal + p) (cog j δ) (cog j δ') := by
  have f (i) := (cog_mild j h').a.price.mul (rate_lip e i)
  simp only [zero_add] at f
  have ha : Price (2 * hVal + p) ((cog j δ).a - (cog j δ').a) := by
    have g := ((f 1).sub (f 0)).div (gap_low h)
    rw [sub_zero] at g
    convert g using 1
    rw [eq_div_iff (gap_low h).ne_zero]
    karith [cog_slope j h, cog_slope j h']
  refine ⟨ha, ?_⟩
  have g := ha.mul (rate_price h 0)
  rw [add_zero] at g
  rw [cog_base, cog_base]
  convert (g.add (f 0)).neg using 1
  karith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round
