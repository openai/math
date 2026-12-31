module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Moving sleeves and station pilot geometry

* `Spine.Glideway`: restrictions of the moving chart between sleeve
  and strip at the **same** exponent.
* `PilotTheory`: includes the corresponding rig chart facts with a
  small mask.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open ZoomCalc Ultra Set Filter
open scoped Matrix
open J T.Glide

variable [Zoom] {w v : ℝ}
local notation "Jac" => T.Glide.jac

namespace J.Trainer

theorem sleeve_sub (h : w ≤ v) : sleeve v ⊆ sleeve w := fun _ hy => High.mono hy h

theorem sleeve_disc {y} (hy : y ∈ sleeve w) : disc w y ⊆ sleeve w := by
  intro z hz
  have : High w (z 2 - y 2) := High.apply hz 2
  change High w (z 2)
  simpa only [sub_add_cancel] using this.add hy

theorem sleeve_wide (w : ℝ) : WideZ (sleeve w) := by
  exact ⟨w, fun _ => sleeve_disc⟩

theorem sleeve_eventually {y} (hy : y ∈ sleeve w) : ∀ᶠ x in nhdsZ y, x ∈ sleeve w :=
  mem_of_superset (disc_mem_nhdsZ w) (sleeve_disc hy)

theorem sleeve_shift4 {y} (hy : y ∈ sleeve w) (a u i : K) :
    y + shift4 a u i ∈ sleeve w := by
  change High w (y 2 + 0)
  rw [add_zero]; exact hy

theorem sleeve_rev {y} (hy : y ∈ sleeve w) : rev y ∈ sleeve w := hy

theorem turn_shift4 (a u : K) {i} (hi : IntK i) : Turn (shift4 a u i 3) := by
  change IntK (_ * i / _)
  rwa [mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne')]

theorem as_shift4 {z : K4} (h₂ : z 2 = 0) (h₃ : Turn (z 3)) :
    ∃ a u i, IntK i ∧ z = shift4 a u i := by
  refine ⟨z 0, z 1, _, h₃, ?_⟩
  ext j
  fin_cases j
  · rfl
  · rfl
  · exact h₂
  · exact (mul_div_cancel₀ _ (mul_ne_zero (by norm_num) K.pi_pos.ne')).symm

theorem leftInverse_jac [ArcTheory] {f g : K4 → K4} {x}
    (hf : HolAt f x) (hg : HolAt g (f x))
    (he : ∀ᶠ y in nhdsZ x, g (f y) = y) :
    (Jac f x).det ≠ 0 ∧ (Jac f x)⁻¹ = Jac g (f x) := by
  have h : Jac g (f x) * Jac f x = 1 :=
    (jac_comp hg hf).symm.trans ((jac_congr he).trans (jac_id x))
  refine ⟨?_, Matrix.inv_eq_left_inv h⟩
  apply right_ne_zero_of_mul
  rw [← Matrix.det_mul, h, Matrix.det_one]; exact one_ne_zero

end J.Trainer

open J.Trainer

/-! ## The moving chart -/

namespace T.Glide.Spine

/-- Inverse linear change of frame. -/
def unmove (b : Spine K) (p : K) (z : K4) : K4 :=
  let a := (z 0 - b.τ p * z 3) / b.ct p
  ![a, (z 1 - b.dz p * z 3 - b.cz p * a) / b.cu p, z 2, z 3]

def unmoveChart (b : Spine K) (p : K) (q : K4) : K4 :=
  b.unmove p (b.ungauss p q)

/-- Context for moving at pitch p and sleeve width w. -/
structure Glideway (b : Spine K) (p : K) (w : ℝ) : Prop where
  regular : b.Regular w
  flown : b.Flown w
  near : b.Near p

section
variable (b : Spine K) (p : K) (y z : K4)

theorem moving_eq : b.moving p y =
    ![b.ct p * y 0 + b.τ p * y 3,
      b.cz p * y 0 + b.cu p * y 1 + b.dz p * y 3, y 2, y 3] := by
  ext j
  fin_cases j <;> simp [moving, dirY, dirU, drift, mul_comm] <;> rfl

theorem moving_two : b.moving p y 2 = y 2 := by rw [moving_eq]; rfl
theorem moving_three : b.moving p y 3 = y 3 := by rw [moving_eq]; rfl

theorem moving_rev : b.moving p (rev y) = rev (b.moving p y) := by
  rw [moving_eq, moving_eq]
  simp [rev, neg_add, -neg_add_rev]

theorem moving_add : b.moving p (y + z) = b.moving p y + b.moving p z := by
  simp only [moving, Pi.add_apply, add_smul, Pi.single_add]
  abel

end

namespace Glideway
variable {b : Spine K} {p : K} (h : b.Glideway p w)

include h

theorem nonneg : 0 ≤ w := h.regular.width

theorem mono (le : w ≤ v) : b.Glideway p v :=
  ⟨h.regular.mono le, h.flown.mono le, h.near⟩

theorem flight : (b.flight p).Valid w := h.flown.flights h.near

theorem unmove_moving (y : K4) : b.unmove p (b.moving p y) = y := by
  have ht : b.ct p ≠ 0 := h.flight.ct_ne
  have hu : b.cu p ≠ 0 := h.flight.cu_ne
  rw [moving_eq]
  ext j
  fin_cases j <;> simp [unmove, mul_div_cancel_left₀ _ ht, mul_div_cancel_left₀ _ hu]

theorem moving_unmove (z : K4) : b.moving p (b.unmove p z) = z := by
  have ht : b.ct p ≠ 0 := h.flight.ct_ne
  have hu : b.cu p ≠ 0 := h.flight.cu_ne
  rw [moving_eq]
  ext j
  fin_cases j <;> simp [unmove, mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hu]

variable {y q : K4}

private theorem small {x : K} (hx : High w x) : |x| < b.near := by
  simpa only [abs_of_pos h.regular.near.pos] using hx.abs_lt h.regular.near.priceLow

theorem in_gdom (hy : y ∈ sleeve w) : (p, y) ∈ b.gdom :=
  ⟨h.near, h.small hy⟩

omit h in
theorem moving_mem (hy : y ∈ sleeve w) : b.moving p y ∈ sleeve w := by
  change High _ _
  rw [moving_two]
  exact hy

theorem in_udom (hq : q ∈ strip p w) : (p, q) ∈ b.udom :=
  ⟨h.near, h.small hq⟩

theorem into : MapsTo (b.moveChart p) (sleeve w) (strip p w) := by
  intro y hy
  have hle := h.regular.gauss_n (h.in_gdom (moving_mem (b := b) (p := p) hy))
  rw [moving_two] at hle
  change High w (y 2) at hy
  have hh := hy.of_abs_le (hle.trans (div_le_self (abs_nonneg _) (by norm_num)))
  rw [sub_sub_eq_add_sub, add_sub_right_comm] at hh
  change High w (b.gauss p _ 2 - p)
  simpa only [add_sub_cancel_right] using hh.sub hy

theorem back : MapsTo (b.unmoveChart p) (strip p w) (sleeve w) := by
  intro q hq
  have hle := h.regular.ungauss_n (h.in_udom hq)
  have hz : High w (p - q 2) := by rw [← neg_sub]; exact High.neg hq
  have hh := hz.of_abs_le (hle.trans (div_le_self (abs_nonneg _) (by norm_num)))
  change High w (b.ungauss p q 2)
  simpa only [sub_add_cancel] using hh.add hz

theorem back_into (hy : y ∈ sleeve w) : b.unmoveChart p (b.moveChart p y) = y := by
  rw [unmoveChart, moveChart, h.regular.ungauss_gauss (h.in_gdom (moving_mem hy)),
    h.unmove_moving]

theorem into_back (hq : q ∈ strip p w) : b.moveChart p (b.unmoveChart p q) = q := by
  rw [moveChart, unmoveChart, h.moving_unmove, h.regular.gauss_ungauss (h.in_udom hq)]

theorem band : strip p w ⊆ b.band := by
  intro q hq
  rw [← h.into_back hq]
  exact h.regular.into (h.in_gdom (moving_mem (h.back hq)))

theorem rev_eq (hy : y ∈ sleeve w) : b.moveChart p (rev y) = rev (b.moveChart p y) := by
  rw [moveChart, moving_rev]
  exact h.regular.gauss_flip (h.in_gdom (moving_mem hy))

private theorem gauss_shift (hy : y ∈ sleeve w) {d : K4}
    (h₂ : d 2 = 0) (h₃ : Turn (d 3)) :
    b.gauss p (y + d) = b.gauss p y + d := by
  let v : K4 := ![0, 0, 0, d 3]
  have hv : Deck v := by
    refine ⟨rfl, ?_, rfl, h₃⟩
    change IntK (0 / _)
    rw [zero_div]
    exact IntK.zero
  have hz : slide (d 0) (d 1) y ∈ sleeve w := by
    change High w (y 2 + 0)
    rw [add_zero]; exact hy
  have e (z : K4) : z + d = slide (d 0) (d 1) z + v := by
    ext j
    fin_cases j <;> simp [slide, v, h₂] <;> rfl
  rw [e y, h.regular.gauss_deck (h.in_gdom hz) hv,
    h.regular.gauss_slide (h.in_gdom hy), ← e]

theorem shift_eq (hy : y ∈ sleeve w) {d : K4}
    (h₂ : d 2 = 0) (h₃ : Turn (d 3)) :
    b.moveChart p (y + d) = b.moveChart p y + b.moving p d := by
  rw [moveChart, moving_add]
  exact h.gauss_shift (moving_mem hy) ((moving_two ..).trans h₂) (by rwa [moving_three])

theorem moving_rate [ArcTheory] {U : Set K4} : ShiftRate w U (b.moving p) := by
  rw [show b.moving p = _ from funext (moving_eq b p)]
  have hu (i) : ShiftRate w U (fun y => y i) := (ShiftRate.id h.nonneg).apply i
  have k {c : K} (hc : Price (-w) c) (i : Fin 4) :
      ShiftRate w U (fun y => c * y i) :=
    (((ShiftRate.id le_rfl).apply i).const_smul hc h.nonneg).mono (zero_add _).le
  apply ShiftRate.pi
  intro i; fin_cases i
  · exact (k h.flight.ct_price _).add (k h.flight.τ_price _)
  · exact ((k h.flight.cz_price _).add (k h.flight.cu_price _)).add (k h.flight.dz_price _)
  · exact hu _
  · exact hu _

theorem gauss_rate : ShiftRate w (sleeve w) (b.gauss p) :=
  h.regular.gauss_reg.slice p (fun _ => h.in_gdom)

variable [ArcTheory]

theorem unmove_rate {U : Set K4} : ShiftRate (4*w) U (b.unmove p) := by
  have hw := h.nonneg
  have u (i) : ShiftRate w U (fun y => y i) := (ShiftRate.id hw).apply i
  have k {c : K} (hc : Price (-w) c) (i : Fin 4) :
      ShiftRate w U (fun y => y i - c * y 3) :=
    (u i).sub ((((ShiftRate.id le_rfl).apply 3).const_smul hc hw).mono (zero_add _).le)
  have dv {r f c} (hf : ShiftRate r U f) (hc : Price (-w) c⁻¹) :
      ShiftRate (r+w) U (fun y => f y / (c : K)) := by
    simp_rw [div_eq_inv_mul]
    exact hf.const_smul hc hw
  have ha := dv (k h.flight.τ_price 0) h.flight.ct_inv_price
  apply ShiftRate.pi
  intro i; fin_cases i
  · exact ha.mono (by linarith)
  · have hb := ha.const_smul h.flight.cz_price hw
    have hc := (k h.flight.dz_price 1).mono (show w ≤ w+w+w by linarith)
    exact (dv (hc.sub hb) h.flight.cu_inv_price).mono (by linarith)
  · exact (u _).mono (by linarith)
  · exact (u _).mono (by linarith)

theorem rate : ShiftRate (2*w) (sleeve w) (b.moveChart p) :=
  (h.gauss_rate.comp h.moving_rate (fun _ => moving_mem) h.nonneg).mono (by linarith)

theorem back_rate : ShiftRate (5*w) (strip p w) (b.unmoveChart p) :=
  (h.unmove_rate.comp (h.regular.ungauss_reg.slice p (fun _ => h.in_udom))
    (mapsTo_univ ..) (by linarith [h.nonneg])).mono (by linarith)

theorem jac_info (hy : y ∈ sleeve w) :
    (Jac (b.moveChart p) y).det ≠ 0 ∧
    (Jac (b.moveChart p) y)⁻¹ = Jac (b.unmoveChart p) (b.moveChart p y) :=
  leftInverse_jac (h.rate.atZ hy) (h.back_rate.atZ (h.into hy))
    ((sleeve_eventually hy).mono fun _ => h.back_into)

theorem price_inv (hy : y ∈ sleeve w) :
    Price (-(5*w)) (Jac (b.moveChart p) y)⁻¹ := by
  rw [(h.jac_info hy).2]
  exact h.back_rate.price_jac (h.into hy)

theorem metric (hy : y ∈ sleeve w) : b.gMoving p y = pull b.g (b.moveChart p) y :=
  (pull_comp b.g (h.gauss_rate.atZ (moving_mem hy)) (h.moving_rate.atZ hy)).symm

theorem metric_cart (hy : y ∈ sleeve w) :
    b.gMoving p y = (b.len^2)⁻¹ • pull b.gCart (b.chart ∘ b.moveChart p) y := by
  rw [h.metric hy, pull_comp b.gCart (h.regular.chart_reg.atZ (h.band (h.into hy))) (h.rate.atZ hy)]
  simp [pull, g]

end Glideway

end T.Glide.Spine

/-! ## Validity of the fixed station -/

variable [Request] [Design] [Forecast]

namespace J.Anchor.Rack.Valid

variable {b : Rack} (hb : b.Valid)

include hb

theorem glideway : b.spine.Glideway b.spot.pJ b.ε :=
  ⟨hb.spine, hb.flown, hb.spine.quiet_near hb.spot.quiet⟩

theorem collar (hw : b.ε ≤ w) : b.spine.Collar b.spot.pJ w b.ε :=
  ⟨hb.spine, hw, hb.spot.interior.le⟩

theorem frame (hw : b.ε ≤ w) : b.stage.frame.Valid w :=
  (hb.flown.mono hw).frame (hb.spine.mono hw) hb.spot.quiet (mon_pos _)

private theorem grid_gap : b.spot.j.Gap b.stage.τ b.stage.Ω (b.p.fy b.p.ν) := by
  have e : b.stage.Ω = _ := hb.flown.omega hb.spot.quiet
  rw [e]; exact hb.spot.gap

private theorem detune : ExactPrice (b.p.ny b.p.D₀) b.stage.detune := by
  have e : b.stage.Φ = _ := hb.flown.phi hb.spot.quiet
  rw [Stage.detune, e]; exact hb.spot.detune

private theorem gap {i j m : K} (hi : IntK i) (hj : IntK j) (hm : IntK m)
    (ne : i ≠ 0 ∨ j ≠ 0) (pi : Price (b.p.fy (-(100*b.p.b'))) i)
    (pj : Price (b.p.fy (-(100*b.p.b'))) j) :
    Low (b.p.fy (3*b.p.ν)) (b.stage.test i j m) := by
  have f := hb.clk.fast_pos.ne'
  have hi' : IntK (b.clk.fast⁻¹ * (i * b.clk.fast)) := by
    rwa [mul_comm i, inv_mul_cancel_left₀ f]
  have r := hb.grid_gap.rational_fast (inv_ne_zero f) hb.fast
    (hb.clk.fast_inv_price.mono (by eprice [b.p.weight_pos]))
    hi' (hb.fast.mul hj) hm.neg (ne.imp_left (mul_ne_zero · f))
    ((pi.mul hb.clk.fast_price).mono (by eprice [b.p.weight_pos]))
    (pj.mono (by eprice [b.p.weight_pos]))
  have e : b.stage.test i j m = 2 * b.spot.j.q *
      (b.stage.τ * (i * b.clk.fast) + b.stage.Ω * j + -m / (2 * b.spot.j.q)) := by
    rw [mul_add, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hb.grid_gap.q_pos.ne'),
      mul_comm _ j, ← sub_eq_add_neg]
    rfl
  rw [e]
  ezprice [r, hb.grid_gap.q_exact, b.p.weight_pos]

theorem stage : b.stage.Valid where
  frame := hb.frame (show b.ε ≤ b.p.fy b.p.geom by eprice [b.p.weight_pos, hb.width])
  clk := hb.clk
  int_P := hb.grid_gap.p_int
  int_Q := hb.grid_gap.q_int
  Q_pos := hb.grid_gap.q_pos
  bezout := by
    obtain ⟨u,v,hu,hv,e⟩ := hb.grid_gap.bezout
    refine ⟨u,v+v,hu,hv.add hv,?_⟩
    change u * b.spot.j.p + _ * b.spot.j.q = 1
    linear_combination e
  Q_price := hb.grid_gap.q_exact.price.mono (by unfold Params.fy; rw [mul_neg])
  Q_inv_price := hb.grid_gap.q_exact.low.inv.mono (by rw [neg_neg])
  detune_ne := hb.detune.ne_zero
  detune_price := hb.detune.price
  detune_inv_price := hb.detune.low.inv.mono (by unfold Params.ny Params.fy; rw [mul_neg, mul_neg])
  gap _ _ _ hi hj hm n pi pj :=
    let g := hb.gap hi hj hm n pi pj
    ⟨g.ne_zero, g.inv.mono (by unfold Params.fy; rw [mul_neg])⟩

end J.Anchor.Rack.Valid

/-! ## Mask calculus -/

namespace J.Trainer.Mask

def identity : Mask := ⟨id, id⟩

def compose (m n : Mask) : Mask := ⟨m.enter ∘ n.enter, n.leave ∘ m.leave⟩

variable {m n : Mask} {p : Params} {f g : K4 → K4} {y : K4}

theorem identity_guard : identity.Guard p w :=
  let h : Map p w id :=
    ⟨fun _ _ => rfl, fun _ _ => mapsTo_id _, Adapted.id,
      fun y _ => by simp only [id, sub_self]; exact Price.zero,
      fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  ⟨h, h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Map.mono (h : Map p w f) (l : w ≤ v) : Map p v f where
  fixes := h.fixes
  into _ k := h.into (l.trans k)
  adapted := (h.adapted.mono l).restrict (sleeve_sub l)
  close _ hy := h.close _ (sleeve_sub l hy)
  shift _ hy := h.shift _ (sleeve_sub l hy)
  rev _ hy := h.rev _ (sleeve_sub l hy)

theorem Guard.mono (h : m.Guard p w) (l : w ≤ v) : m.Guard p v :=
  ⟨h.enter.mono l, h.leave.mono l, fun _ hy => h.leave_enter (sleeve_sub l hy),
    fun _ hy => h.enter_leave (sleeve_sub l hy)⟩

theorem Map.high (h : Map p w f) (hy : y ∈ sleeve w)
    (hv : v < p.fy (1.5 * p.cost)) : High v (f y - y) :=
  (h.close _ hy).high hv

private theorem Map.diff (h : Map p w f) (hy : y ∈ sleeve w) (l : v ≤ w)
    (hv : v < p.fy (1.5 * p.cost)) {z} (hz : z ∈ disc w y) :
    High v (f z - f y) := by
  rw [show f z - f y = (f z - z) + (z - y) - (f y - y) by abel]
  exact ((h.high (sleeve_disc hy hz) hv).add (High.mono hz l)).sub (h.high hy hv)

theorem Map.rate (h : Map p w f) (hw : 0 ≤ w) : ShiftRate w (sleeve w) f :=
  ⟨h.adapted, fun _ hy _ => h.diff hy hw (by eprice [p.weight_pos])⟩

theorem Map.comp (h : Map p w f) (k : Map p w g) (hw : w < p.fy (1.5 * p.cost)) :
    Map p w (f ∘ g) where
  fixes y e := by rw [Function.comp_apply, k.fixes y e, h.fixes y e]
  into _ l := (h.into l).comp (k.into l)
  adapted := h.adapted.comp_of_disc k.adapted (k.into le_rfl)
    (fun _ hy _ => k.diff hy le_rfl hw)
  close y hy := by
    rw [Function.comp_apply, ← sub_add_sub_cancel _ (g y) y]
    exact (h.close _ (k.into le_rfl hy)).add (k.close _ hy)
  shift y hy a u i hi := by
    rw [Function.comp_apply, k.shift _ hy _ _ _ hi, h.shift _ (k.into le_rfl hy) _ _ _ hi]; rfl
  rev y hy := by rw [Function.comp_apply, k.rev _ hy]; exact h.rev _ (k.into le_rfl hy)

theorem Guard.compose (h : m.Guard p w) (k : n.Guard p w) (hw : w < p.fy (1.5 * p.cost)) :
    (m.compose n).Guard p w :=
  ⟨h.enter.comp k.enter hw, k.leave.comp h.leave hw,
    k.leave_enter.comp h.leave_enter (k.enter.into le_rfl),
    h.enter_leave.comp k.enter_leave (h.leave.into le_rfl)⟩

end J.Trainer.Mask

/-! ## Roads -/

namespace J.Anchor.Rack

/-- A pilot desk at one width. -/
structure Depot (b : Rack) (m : Mask) (w : ℝ) : Prop where
  valid : b.Valid
  wide : b.ε ≤ w
  guard : m.Guard b.p w

namespace Depot

variable {b : Rack} {m : Mask} (h : b.Depot m w)
variable {y z q : K4}
include h

theorem mono (l : w ≤ v) : b.Depot m v := ⟨h.valid, h.wide.trans l, h.guard.mono l⟩

theorem nonneg : 0 ≤ w := h.valid.pos.le.trans h.wide

theorem collar : b.spine.Collar b.spot.pJ w b.ε := h.valid.collar h.wide

theorem glideway : b.spine.Glideway b.spot.pJ w := h.valid.glideway.mono h.wide

theorem into : MapsTo (b.forward m) (sleeve w) (b.strip w) :=
  h.glideway.into.comp (h.guard.enter.into le_rfl)

theorem backward : MapsTo (b.backward m) (b.strip w) (sleeve w) :=
  (h.guard.leave.into le_rfl).comp h.glideway.back

theorem backward_forward : LeftInvOn (b.backward m) (b.forward m) (sleeve w) :=
  h.guard.leave_enter.comp (fun _ => h.glideway.back_into) (h.guard.enter.into le_rfl)

theorem forward_backward : LeftInvOn (b.forward m) (b.backward m) (b.strip w) :=
  LeftInvOn.comp (fun _ => h.glideway.into_back) h.guard.enter_leave h.glideway.back

theorem shift (hy : y ∈ sleeve w) (a u i) (hi : IntK i) :
    b.forward m (y + shift4 a u i) = b.forward m y + b.moving (shift4 a u i) := by
  rw [forward, h.guard.enter.shift _ hy _ _ _ hi]
  exact h.glideway.shift_eq (h.guard.enter.into le_rfl hy) rfl (turn_shift4 a u hi)

theorem rev_eq (hy : y ∈ sleeve w) :
    b.forward m (rev y) = rev (b.forward m y) := by
  rw [forward, h.guard.enter.rev _ hy]
  exact h.glideway.rev_eq (h.guard.enter.into le_rfl hy)

theorem band (hy : y ∈ sleeve w) : b.forward m y ∈ b.spine.band :=
  h.collar.band (h.into hy)

theorem via_into : MapsTo (b.via m) (sleeve w) (b.Z w) :=
  fun _ hy => h.collar.chart_mem (h.into hy)

private theorem deck_forward (hz : z ∈ sleeve w) (hd : Deck (b.moving (y - z))) :
    Deck (b.forward m y - b.forward m z) := by
  have h₂ := hd.2.2.1
  have h₃ := hd.2.2.2
  rw [moving, Spine.moving_two] at h₂
  rw [moving, Spine.moving_three] at h₃
  obtain ⟨a,u,i,hi,e⟩ := as_shift4 h₂ h₃
  rw [show y = z + shift4 a u i by rw [← e]; abel,
    h.shift hz _ _ _ hi, add_sub_cancel_left, ← e]
  exact hd

theorem shift_exists {d : K4} (h₂ : d 2 = 0) (h₃ : Turn (d 3)) :
    ∃ a u i, IntK i ∧ b.moving (shift4 a u i) = d := by
  obtain ⟨a,u,i,hi,e⟩ := as_shift4 (z := b.unmove d) h₂ h₃
  refine ⟨a,u,i,hi,?_⟩
  rw [← e]; exact h.glideway.moving_unmove _

private theorem deck_backward (hy : y ∈ sleeve w) (hz : z ∈ sleeve w)
    (hd : Deck (b.forward m y - b.forward m z)) : Deck (b.moving (y - z)) := by
  obtain ⟨a,u,i,hi,e⟩ := h.shift_exists hd.2.2.1 hd.2.2.2
  have r : y = z + shift4 a u i := by
    apply h.backward_forward.injOn hy (sleeve_shift4 hz ..)
    rw [h.shift hz _ _ _ hi, e]
    abel
  rw [r, add_sub_cancel_left, e]
  exact hd

theorem via_eq (hy : y ∈ sleeve w) (hz : z ∈ sleeve w) :
    b.via m y = b.via m z ↔ Deck (b.moving (y - z)) :=
  (h.valid.spine.chart_eq (h.band hy) (h.band hz)).trans
    ⟨h.deck_backward hy hz, h.deck_forward hz⟩

theorem via_rev (hy : y ∈ sleeve w) : b.via m (rev y) = AxK.rev (b.via m y) := by
  rw [via, h.rev_eq hy]
  exact h.valid.spine.chart_flip (h.band hy)

theorem via_shift (hy : y ∈ sleeve w) (a u i) (hi : IntK i) :
    let d := b.moving (shift4 a u i)
    b.via m (y + shift4 a u i) = AxK.shiftT (d 0) (AxK.rot (d 1) (b.via m y)) := by
  dsimp only
  rw [via, h.shift hy _ _ _ hi]
  apply h.valid.spine.chart_shift_turn (h.band hy)
  · rw [moving, Spine.moving_two]; rfl
  · rw [moving, Spine.moving_three]; exact turn_shift4 a u hi

theorem onto : SurjOn (b.via m) (sleeve w) (b.Z w) := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := h.collar.onto hx
  exact ⟨_, h.backward hq, congrArg b.spine.chart (h.forward_backward hq)⟩

variable [ArcTheory]

theorem close (hy : y ∈ sleeve w) :
    Price (b.p.fy b.p.cost) (b.forward m y - b.spine.moveChart b.spot.pJ y) :=
  (h.valid.glideway.rate.price_diff (sleeve_sub h.wide hy) (h.guard.enter.close _ hy)
    (by eprice [h.valid.width, b.p.weight_pos])).mono (by eprice [h.valid.width, b.p.weight_pos])

theorem rate : ShiftRate (3*w) (sleeve w) (b.forward m) :=
  (h.glideway.rate.comp (h.guard.enter.rate h.nonneg) (h.guard.enter.into le_rfl)
    (by linarith [h.nonneg])).mono (by linarith)

theorem backward_rate : ShiftRate (6*w) (b.strip w) (b.backward m) :=
  ((h.guard.leave.rate h.nonneg).comp h.glideway.back_rate h.glideway.back h.nonneg).mono
    (by linarith)

theorem jac_info (hy : y ∈ sleeve w) :
    (Jac (b.forward m) y).det ≠ 0 ∧
    (Jac (b.forward m) y)⁻¹ = Jac (b.backward m) (b.forward m y) :=
  leftInverse_jac (h.rate.atZ hy) (h.backward_rate.atZ (h.into hy))
    ((sleeve_eventually hy).mono fun _ hx => h.backward_forward hx)

theorem via_rate : ShiftRate (4*w) (sleeve w) (b.via m) :=
  (h.valid.spine.chart_reg.comp h.rate (fun _ => h.band) h.valid.pos.le).mono
    (by linarith [h.wide])

theorem back_rate : ShiftRate (7*w)
    {cx | ∃ q ∈ b.strip w, |q 1 - cx.1.1| < 1 ∧ |q 3 - cx.1.2| < 1 ∧ b.spine.chart q = cx.2}
    (Function.uncurry (b.back m)) := by
  refine (h.backward_rate.comp (h.valid.spine.unchart_reg.restrict ?_) ?_
    (by linarith [h.nonneg])).mono (by linarith [h.wide])
  · rintro ⟨c,x⟩ ⟨q,hq,h₁,h₂,e⟩
    exact ⟨q,h.collar.band hq,h₁.trans (by norm_num),h₂.trans (by norm_num),e⟩
  · rintro ⟨c,x⟩ ⟨q,hq,h₁,h₂,e⟩
    change b.spine.chart q = x at e
    change b.spine.unchart c x ∈ _
    rw [← e, h.valid.spine.unchart_chart (h.collar.band hq) (h₁.trans (by norm_num))
      (h₂.trans (by norm_num))]
    exact hq

theorem patch_rate (hy : y ∈ sleeve w) :
    ShiftRate (7*w) (disc (2*w) (b.via m y)) (b.back m (guess (b.forward m y))) := by
  refine (h.backward_rate.comp (h.valid.spine.unchart_reg.slice _ ?_) ?_
    (by linarith [h.nonneg])).mono (by linarith [h.wide])
  · exact fun _ hx => h.collar.branch (h.into hy) (disc_anti (by linarith [h.wide]) hx)
  · exact fun _ hx => h.collar.unchart_mem (h.into hy) (disc_anti (by linarith [h.wide]) hx)

omit [ArcTheory] in
theorem via_back (hy : y ∈ sleeve w) {x} (hx : x ∈ disc (2*w) (b.via m y)) :
    b.back m (guess (b.forward m y)) x ∈ sleeve w ∧
    b.via m (b.back m (guess (b.forward m y)) x) = x := by
  have hx' := disc_anti (show w + b.ε ≤ 2*w by linarith [h.wide]) hx
  have z := h.collar.unchart_mem (h.into hy) hx'
  refine ⟨h.backward z, ?_⟩
  rw [via, back, h.forward_backward z]
  exact h.collar.chart_unchart (h.into hy) hx'

omit [ArcTheory] in
theorem back_via (hy : y ∈ sleeve w) :
    b.back m (guess (b.forward m y)) (b.via m y) = y := by
  rw [back, via, h.valid.spine.unchart_chart (h.band hy) (by simp [guess]) (by simp [guess])]
  exact h.backward_forward hy

theorem via_info (hy : y ∈ sleeve w) :
    (Jac (b.via m) y).det ≠ 0 ∧ Price (-(7*w)) (Jac (b.via m) y)⁻¹ := by
  let g := b.back m (guess (b.forward m y))
  have idt : b.via m ∘ g =ᶠ[nhdsZ (b.via m y)] id :=
    mem_of_superset (disc_mem_nhdsZ (2*w)) fun _ hx => (h.via_back hy hx).2
  have he := h.back_via hy
  have hj := jac_congr idt
  rw [jac_comp (by rw [he]; exact h.via_rate.atZ hy)
    ((h.patch_rate hy).atZ mem_disc_self), he] at hj
  have hk := hj.trans (jac_id _)
  constructor
  · apply left_ne_zero_of_mul
    rw [← Matrix.det_mul, hk, Matrix.det_one]; exact one_ne_zero
  · rw [Matrix.inv_eq_right_inv hk]
    exact (h.patch_rate hy).price_jac mem_disc_self

variable [D.Geo.Locate]

theorem reader : ∃ r : Hy ((Fin 4 → ℝ) → (Fin 4 → ℝ)),
    ∀ x ∈ b.Z w, ∀ X : Hy (Fin 4 → ℝ), Reads x X → ∃ y ∈ sleeve w, b.via m y = x ∧ Reads y (r X) := by
  obtain ⟨f,hf⟩ := h.valid.spine.exists_reader
  obtain ⟨g,hg⟩ := h.backward_rate.lifts
  refine ⟨g ∘ f, ?_⟩
  intro x hx X rx
  obtain ⟨q,hq,rfl,rq⟩ := hf x (h.collar.tube hx) rx
  change High _ (_ - _) at hx
  rw [h.valid.spine.pitch_chart hq] at hx
  exact ⟨_, h.backward hx, congrArg b.spine.chart (h.forward_backward hx), hg hx rq⟩

theorem roads : b.Roads m w where
  strip_sub := h.collar.band
  zone_sub := h.collar.tube
  forward_into := h.into
  backward_into := h.backward
  backward_forward := h.backward_forward
  forward_backward := h.forward_backward
  forward_close _ := h.close
  forward_shift _ := h.shift
  forward_rev _ := h.rev_eq
  via_into := h.via_into
  via_eq _ hy _ := h.via_eq hy
  via_shift _ := h.via_shift
  via_rev _ := h.via_rev
  forward_rate := h.rate.mono (by linarith [h.nonneg])
  backward_rate := h.backward_rate.mono (by linarith [h.nonneg])
  via_rate := h.via_rate.mono (by linarith [h.nonneg])
  back_rate := h.back_rate.mono (by linarith [h.nonneg])
  forward_det _ hy := (h.jac_info hy).1
  forward_jac _ hy := (h.rate.price_jac hy).mono (by linarith [h.nonneg])
  forward_jac_inv _ hy := by
    rw [(h.jac_info hy).2]
    exact (h.backward_rate.price_jac (h.into hy)).mono (by linarith [h.nonneg])
  via_det _ hy := (h.via_info hy).1
  via_jac _ hy := (h.via_rate.price_jac hy).mono (by linarith [h.nonneg])
  via_jac_inv _ hy := (h.via_info hy).2.mono (by linarith [h.nonneg])
  reader := h.reader

end Depot

end J.Anchor.Rack

omit [Zoom] in
theorem J.Trainer.pilotTheory [ArcTheory] [D.Geo.Locate] : PilotTheory where
  valid hb := hb.stage
  roads hb l _ g hw := ((Anchor.Rack.Depot.mk hb l g).mono hw).roads

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Trainer.pilotTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
