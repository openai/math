module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.RGeometryGlideCounterPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Face

/-!
# Glider passage

The stationary drift map with a variable gap, in pocket coordinates;
cf. ADS rgeo,dann. This file prepares its algebra, in particular
axial equivariance and depth preservation. Relative-width arguments
will use these symmetries even for points quite far apart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Passage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Zoom] (b : Ann K)

/-- Pitch corresponding to pocket row. -/
def pitch (q : K4) := b.atDepth (q 2)

/-- Strip of interest; inside pocket band. -/
def strip : Set K4 := {q | b.Near (pitch b q)}

/-- Shift along the glider by a prescribed change in Y-coordinate. -/
def move (q : K4) (h : K) : K4 :=
  b.unpocket (b.advance (b.pocket q, h / b.a))

variable {b} {w : ℝ} (r : b.Regular w) {p : K} {q : K4}

/-! ## Pitch and angle -/

include r
theorem band (hq : q ∈ strip b) : q ∈ b.pocketBand :=
  r.near_wide hq

theorem move_x (hq : q ∈ strip b) (h : K) :
    move b q h 2 = q 2 := by
  change b.x (b.advance _ 2) = _
  rw [r.advance_p (q := b.pocket q) hq]
  exact b.x_atDepth r.a.pos.ne' _

theorem move_y (hq : q ∈ strip b) (h : K) :
    move b q h 3 = q 3 + h := by
  change b.advance _ 3 * b.a = _
  rw [r.advance_s (q := b.pocket q) hq]
  exact show (q 3 / b.a + _) * _ = _ by rw [← add_div, div_mul_cancel₀ _ r.a.pos.ne']

theorem move_mem (hq : q ∈ strip b) (h : K) :
    move b q h ∈ strip b := by
  change b.Near (pitch b _)
  rw [pitch, move_x r hq]
  exact hq

theorem move_zero (hq : q ∈ strip b) :
    move b q 0 = q := by
  rw [move, zero_div, r.advance_zero (q := b.pocket q) hq, r.unpocket_pocket]

omit r in
private theorem eq4 {x y : K4}
    (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) (d : x 3 = y 3) : x = y := by
  funext i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

theorem bend {v : View} (hv : v.q ∈ strip b) (y : K) :
    v.bend b y = ⟨v.leg, move b v.q (y - v.Y)⟩ := by
  let z := move b v.q (y - v.Y)
  have tuple (p : K4) (e : p 2 = v.x) (f : p 3 = y) :
      ![p 0, p 1, v.x, y] = p := eq4 rfl rfl e.symm f.symm
  exact congrArg (View.mk v.leg)
    (tuple z (move_x r hv _) ((move_y r hv _).trans (add_sub_cancel ..)))

/-! ## Symmetries -/

omit r

/-- Combined axial and angular translation, in pocket units.
The depth component is zero. `t` is chart-time translation;
`z` rotates; `n` will be taken through full turns only. -/
def shift (b : Ann K) (t z n : K) : K4 :=
  ![t / b.red / b.pocketUnit, z * 3 / b.pocketUnit, 0, n * b.a]

theorem shift_x (t z n : K) :
    (q + shift b t z n) 2 = q 2 := add_zero _

theorem shift_mem (hq : q ∈ strip b) (t z n : K) :
    q + shift b t z n ∈ strip b := by
  change b.Near (pitch b _)
  rw [pitch, shift_x]
  exact hq

theorem shift_y (t z n : K) :
    (q + shift b t z n) 3 = q 3 + n * b.a := rfl

theorem turn_zero : Turn 0 := by
  rw [Turn, zero_div]
  exact .zero

private theorem deck {n} (hn : Turn n) : Deck ![0, 0, 0, n] :=
  ⟨rfl, turn_zero, rfl, hn⟩

private theorem sum_shift (t z n : K) :
    q + ![t, z, 0, n] = slide t z q + ![0, 0, 0, n] := by
  rewrite [slide, add_assoc]
  apply congrArg (q + ·)
  apply eq4
  · exact (add_zero t).symm
  · exact (add_zero z).symm
  · exact (add_zero (0 : K)).symm
  · exact (zero_add n).symm

theorem unpocket_shift (t z n : K) :
    b.unpocket (q + ![t, z, 0, n]) = b.unpocket q + shift b t z n := by
  apply eq4
  · change (_ + t) / _ / _ = _
    rw [add_div, add_div]; rfl
  · change (_ + z) * _ / _ = _
    rw [add_mul, add_div]; rfl
  · change b.x (_ + 0) = b.x _ + 0
    rw [add_zero, add_zero]
  · change (_ + n) * _ = _
    rw [add_mul]; rfl

include r

theorem pocket_shift (t z n : K) :
    b.pocket (q + shift b t z n) = b.pocket q + ![t, z, 0, n] := by
  have e := unpocket_shift (b := b) (q := b.pocket q) t z n
  rw [r.unpocket_pocket] at e
  rw [← e, r.pocket_unpocket]

/-- How translation reads in the exterior. -/
theorem chart_shift (hq : q ∈ b.pocketBand) (t z : K) {n} (hn : Turn n) :
    b.pocketChart (q + shift b t z n) =
      AxK.shiftT t (AxK.rot z (b.pocketChart q)) := by
  unfold Ann.pocketChart
  dsimp only [Function.comp_apply]
  have hp : b.pocket q ∈ b.band := hq
  rw [← r.chart_slide hp, pocket_shift r]
  apply (r.chart_eq _ _).mpr
  · rw [sum_shift, add_sub_cancel_left]
    exact deck hn
  · change b.Wide (b.pocket q 2 + 0)
    rw [add_zero]; exact hp
  · change b.Wide (b.pocket q 2 + 0)
    rw [add_zero]; exact hp

/-- Equivariance on the strip. -/
theorem move_shift (hq : q ∈ strip b) (t z : K) {n} (hn : Turn n) (h : K) :
    move b (q + shift b t z n) h = move b q h + shift b t z n := by
  have hp : b.Near (slide t z (b.pocket q) 2) := by
    change b.Near (_ + 0)
    rw [add_zero]; exact hq
  unfold move
  rw [pocket_shift r, sum_shift, r.advance_deck hp _ (deck hn),
    r.advance_slide (q := b.pocket q) hq, ← sum_shift, unpocket_shift]

/-- Displacement depends only on x and Y. -/
theorem increment (hq : q ∈ strip b) {u : K4} (hx : q 2 = u 2) (hy : q 3 = u 3) (h : K) :
    move b q h - q = move b u h - u := by
  let v := b.pocket u - b.pocket q
  have ev : v = ![v 0, v 1, 0, 0] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact sub_eq_zero.mpr (congrArg b.atDepth hx.symm)
    · exact sub_eq_zero.mpr (congrArg (· / b.a) hy.symm)
  have ep : b.pocket u = b.pocket q + v := (add_sub_cancel ..).symm
  have eu : u = q + shift b (v 0) (v 1) 0 := by
    conv => lhs; rw [← r.unpocket_pocket u, ep, ev]
    rw [unpocket_shift, r.unpocket_pocket]
  rw [eu, move_shift r hq _ _ turn_zero, add_sub_add_right_eq_sub]

/-! ## Cost of pocket conversion -/

omit r

private theorem rate_diag {f : K4 → K4} {U : Set K4}
    (h : ∀ i, ∃ c d, Price (-w) c ∧ ∀ q, f q i = q i * c + d) :
    ShiftRate w U f := by
  refine ⟨⟨.pi ?_, fun _ _ => hol_pi_iff.mpr ?_⟩, ?_⟩
  · intro i
    obtain ⟨c, d, _, e⟩ := h i
    simp_rw [e]
    exact ((LiftsOn.id.apply i).mul (.const _)).add (.const _)
  · intro i
    obtain ⟨c, d, _, e⟩ := h i
    simp_rw [e]
    exact ((Hol.id.apply i).mul (.const _)).add (.const _)
  · intro q _ u hu
    refine high_pi_iff.mpr fun i => ?_
    obtain ⟨c, d, hc, e⟩ := h i
    rw [Pi.sub_apply, e, e, add_sub_add_right_eq_sub, ← sub_mul]
    simpa only [add_neg_cancel, Pi.sub_apply] using (High.apply hu i).mul_price hc

private theorem three : ExactPrice 0 (3 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (c := 3) (by norm_num)

include r

private theorem red : ExactPrice 0 b.red := by
  rw [r.red]
  simpa only [zero_div] using three.sqrt (by norm_num)

theorem pocket_rate {U : Set K4} :
    ShiftRate (2 * w) U b.pocket := by
  have pu : Price (-(2 * w)) b.pocketUnit := by
    rw [Spine.pocketUnit, div_eq_mul_inv, two_mul, neg_add]
    exact r.len.val.mul r.a.inv
  have pa := r.a.inv.mono (show -(2 * w) ≤ _ by linarith only [r.width])
  apply rate_diag
  intro i
  fin_cases i
  · refine ⟨_, 0, (pu.mul (red r).price).mono (by simp), fun q => ?_⟩
    rw [add_zero, ← mul_assoc]
    rfl
  · refine ⟨_, 0, (pu.mul three.inv.price).mono (by simp), fun q => ?_⟩
    rw [add_zero, ← mul_assoc, ← div_eq_mul_inv]
    rfl
  · refine ⟨_, b.pdag, pa, fun q => ?_⟩
    rw [← div_eq_mul_inv, add_comm]
    rfl
  · refine ⟨_, 0, pa, fun q => ?_⟩
    rw [add_zero, ← div_eq_mul_inv]
    rfl

theorem unpocket_rate {U : Set K4} :
    ShiftRate (2 * w) U b.unpocket := by
  have pu : Price (-(2 * w)) b.pocketUnit⁻¹ := by
    rw [Spine.pocketUnit, inv_div, div_eq_mul_inv, two_mul, neg_add]
    exact r.a.val.mul r.len.inv
  have pa := r.a.val.mono (show -(2 * w) ≤ _ by linarith only [r.width])
  apply rate_diag
  intro i
  fin_cases i
  · refine ⟨_, 0, ((red r).inv.price.mul pu).mono (by simp), fun q => ?_⟩
    rw [add_zero, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv]
    rfl
  · refine ⟨_, 0, (three.price.mul pu).mono (by simp), fun q => ?_⟩
    rw [add_zero, ← mul_assoc, ← div_eq_mul_inv]
    rfl
  · refine ⟨_, -(b.pdag * b.a), pa, fun q => ?_⟩
    rw [← sub_eq_add_neg, ← sub_mul, mul_comm]
    rfl
  · exact ⟨_, 0, pa, fun q => (add_zero _).symm⟩

/-! ## Lifts on the strip -/

open Set

theorem lifts : LiftsOn (Function.uncurry (move b)) (strip b ×ˢ univ) := by
  let U : Set (K4 × K) := strip b ×ˢ univ
  have pq : LiftsOn (fun x => b.pocket x.1) U :=
    (pocket_rate r).lifts.comp LiftsOn.id.fst (mapsTo_univ ..)
  have pushed := r.advance_lifts.comp
    (pq.pair (LiftsOn.id.snd.div (.const _) (fun _ _ => r.a.pos.ne')))
    fun _ hx => hx.1
  exact (unpocket_rate r).lifts.comp pushed (mapsTo_univ ..)

theorem pos_lifts :
    LiftsOn (b.pocketChart ∘ Function.uncurry (move b)) (strip b ×ˢ univ) :=
  r.chart_reg.lifts.comp
    ((pocket_rate r).lifts.comp (lifts r) (mapsTo_univ ..))
    fun _ hx => band r (move_mem r hx.1 _)

variable [ArcTheory]

/-! ## Width and velocity -/

theorem rate :
    ShiftRate (30 * w) (strip b ×ˢ {t | Price 0 t}) (Function.uncurry (move b)) := by
  have hw := r.width
  let U := strip b ×ˢ {t : K | Price 0 t}
  have i := ShiftRate.id (U := U) le_rfl
  have qp := (pocket_rate r).comp i.fst (mapsTo_univ ..) (by positivity)
  have t : ShiftRate (0 + w) U (fun p => p.2 / b.a) := by
    simp_rw [div_eq_mul_inv]
    exact i.snd.smul_const r.a.inv hw
  have f := (r.advance_rate hw).comp (qp.pair (t.mono (by linarith)))
    (fun x hx => ⟨hx.1, ?_⟩) (by positivity)
  · exact (((unpocket_rate r).comp f (mapsTo_univ ..) (by positivity)).mono (by linarith))
  · simpa only [zero_add, div_eq_mul_inv] using Price.mul hx.2 r.a.inv

theorem curve (hq : q ∈ strip b) :
    HasDifZ (fun t => b.pocketChart (move b q (b.a * t))) 0 1
      (difZ b.chart (b.pocket q) (b.vel (b.pocket q))) := by
  have hp : b.Near (b.pocket q 2) := hq
  dsimp only [move, Ann.pocketChart, Function.comp_apply]
  simp_rw [r.pocket_unpocket, mul_div_cancel_left₀ _ r.a.pos.ne']
  have a := (r.advance_curve hp 0).comp
    (r.pilot_chart (r.near_wide (r.advance_near hp 0)))
  rw [r.advance_zero hp] at a
  exact a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Passage
