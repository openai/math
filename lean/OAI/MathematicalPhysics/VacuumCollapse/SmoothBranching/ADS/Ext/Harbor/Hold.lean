module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRHarborPaint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBEEZoom

/-!
# Bringing back the outer metric: estimates

For ADS `rattach`, compact axial chart and chamber clocks. We check the
outer metric in this chart (the shed) has appropriate regularity, including
width in angular and time moves, and the estimates by comparison with
the stationary pilot, which was provided in `Faro`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open Ultra ZoomCalc
open scoped Matrix Matrix.Norms.Elementwise

namespace Hold
open AxK
open Cal Set Filter G
open Wave (Seat)
open DriftTime Shoal Warp

attribute [local instance] Faro.beacon Shoal.aurora Paint.shed
open scoped Gear

variable [Request] [Design] [Block]

variable {x y : KV 4}

/-- Rotation and time-shift. -/
def driftBy (t z : K) (x : KV 4) := shiftT t (rot z x)

def helix [Keel] [Bell] : T.Screw K := ⟨ratio⁻¹, -yaw⟩

section
variable [Morn] [Iris] [Keel] [Bell]

def gate (x : KV 4) := slip (helix.map x)

def freight := chart gate Keel.core

/-- Stationary proxy, after clocks. -/
def soft := chart helix.map glow

end

variable [Morn] [Iris] [Iris.Mass] [Keel] [Seat] [Outer] [Bell] [AlmanacTables]

/-- Bundle for the block verification. -/
class Here : Prop where
  gear : Gear
  sky : Iris.Glow
  ready : Morn.Ready
  af : Screen.AFTheory
  screw : T.Screw.Theory
  chord : Tuned
  supplies : OuterBeforeAPI
  beats : Rigged

theorem enters [Gear] [Iris.Glow] [Morn.Ready] [Screen.AFTheory] [T.Screw.Theory]
    [Tuned] [OuterBeforeAPI] [Rigged] : Here := by
  constructor <;> infer_instance

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Harbor.Hold.enters

namespace Here
attribute [scoped instance] gear sky ready af screw chord supplies beats
end Here

open scoped Here

variable [Here]

theorem helix_close : T.Screw.Close (0.8 * s 800) helix 1 := by
  constructor
  · change Price _ (ratio⁻¹ - 1)
    rw [← one_div, div_sub_one ratio_pos.ne', ← neg_sub]
    exact (ratio_price.neg.div ratio_unit.low).mono (by karith)
  · change Price _ (-yaw - 0)
    rw [sub_zero]
    exact yaw_price.neg.mono (by eprice [])

theorem mild : helix.Mild := T.Screw.Theory.mild (by eprice []) helix_close

theorem helix_draw : DrawsAt helix.map watch.unscrew x := by
  let f : Hy (T.Screw ℝ) := ⟨watch.a⁻¹, -watch.b⟩
  have e : ∀ [UIdx], watch.unscrew = f.map := by
    intro
    funext p
    change _ = Ax.rot (-watch.b * p 0)
      (vec4 (watch.a⁻¹ * p 0) (p 1) (p 2) (p 3))
    rw [HarborClock.unscrew, neg_mul, div_eq_inv_mul]
    exact ext4 rfl rfl rfl rfl
  have r : Reads helix f := ⟨reads_ratio.inv ratio_pos.ne', reads_yaw.neg⟩
  have d : DrawsAt helix.map f.map x :=
    ⟨univ, ⟨0, subset_univ _⟩, T.Screw.Theory.models_map r, T.Screw.Theory.tame_map r⟩
  exact d.congr_raw fun _ _ => .of_forall (congrFun e _)

theorem bank_space (hx : x ∈ bank) : Price 0 (ksp x) :=
  price_srad_iff.mp (wide_lagoon.upper (bank_wide hx))

theorem helix_bank (hx : x ∈ bank) : helix.map x ∈ bank := by
  rw [T.Screw.Theory.zoom.move]
  exact bank_cove.axial _ (bank_cove.time _ hx)

theorem helix_wide (hx : x ∈ bank) : helix.map x ∈ wide 4.4 := bank_wide (helix_bank hx)

theorem helix_hol : Hol helix.map (disc width x) :=
  (T.Screw.Theory.hol_map mild.b _).mono (disc_anti Crest.width_pos.le)

theorem helix_disc (hx : x ∈ bank) :
    MapsTo helix.map (disc width x) (disc width (helix.map x)) :=
  T.Screw.Theory.map_disc Crest.width_pos.le mild (bank_space hx)

theorem gate_draw (hx : x ∈ bank) : DrawsAt gate Paint.gate x := by
  have t := (Paint.slip_draw Paint.board (helix_wide hx)).comp helix_draw
  exact t

theorem gate_hol (hx : x ∈ bank) : Hol gate (disc width x) :=
  (slip_hol (helix_wide hx)).comp helix_hol (helix_disc hx)

theorem gate_disc (hx : x ∈ bank) : MapsTo gate (disc width x) (disc width (gate x)) :=
  fun _ hy => slip_disc (helix_wide hx) (helix_disc hx hy)

theorem face (hx : x ∈ bank) :
    ∀ y ∈ disc width (gate x), y ∈ Keel.reach ∧ srad y ≤ 5 := by
  intro y hy
  have b : srad (gate x) ∈ Icc (3 + 11.5*κ) 4.367 := slip_bound (helix_bank hx)
  have h : High width (srad y - srad (gate x)) := by
    obtain ⟨_, p, r⟩ := mem_disc.mp hy
    exact ⟨_, p, price_srad_sub r⟩
  have k : 0 < κ := mon_pos _
  have l := h.abs_lt (show Low width κ by unfold κ; kgrow [])
  rw [abs_of_pos k] at l
  have a : 3 + 10 * κ ≤ srad y := by karith [(abs_lt.mp l).1, b.1, k]
  have u : srad y ≤ 5 := by
    karith [(abs_le.mp (small (h.mono Crest.width_pos.le))).2, b.2]
  exact ⟨⟨a, u.trans (by kgrow [])⟩, u⟩

theorem reach_gate (hx : x ∈ bank) : gate x ∈ Keel.reach ∧ srad (gate x) ≤ 5 :=
  face hx _ mem_disc_self

theorem draw (hx : x ∈ bank) : DrawsAt freight Shed.g x := by
  have d : DrawsAt Keel.core Outer.core (gate x) :=
    ⟨Keel.reach, ⟨width, fun _ hy => (face hx _ hy).1⟩, OuterBeforeAPI.core_models,
      OuterBeforeAPI.core_tame⟩
  have t := Paint.drawChart (gate_draw hx) ⟨_, gate_hol hx⟩ d
  exact t

theorem lands (hx : x ∈ bank) : standard.shed x = freight x :=
  ((draw hx).reads (Reads.rep x)).ofZ_eq

theorem gate_jac (hx : x ∈ bank) : Price 0 (Jac gate x) := by
  have i := niceV_zoom.mpr (show HolAt slip (helix.map x) from ⟨_, slip_hol (helix_wide hx)⟩)
  unfold gate
  rw [Jac_comp i (T.Screw.Theory.nice helix x), T.Screw.Theory.jac]
  exact ((slip_jac (helix_wide hx)).1.mul (T.Screw.Theory.jet_price mild (bank_space hx))).mono
    (by karith)

section Travel

variable (t z : K)

private theorem shift_hol : HolAt (shiftT t) x := by
  have h := hol_shiftT.comp (U := univ) ((Hol.const t).pair Hol.id) (mapsTo_univ _ _)
  exact h.atZ .univ

private theorem drift_hol : HolAt (driftBy t z) x :=
  (shift_hol t).comp ((hol_rot_const z).atZ .univ)

private theorem drift_jac : Jac (driftBy t z) x = rotM z := by
  unfold driftBy
  rw [Jac_comp (niceV_zoom.mpr (shift_hol t))
    (niceV_zoom.mpr ((hol_rot_const z).atZ .univ)), jac_shiftT, jac_rot, one_mul]

theorem drift_bank (hx : x ∈ bank) : driftBy t z x ∈ bank :=
  bank_cove.time t (bank_cove.axial z hx)

theorem steer (hx : x ∈ bank) :
    gate (driftBy t z x) = driftBy (helix.a * t) (helix.b * t + z) (gate x) := by
  have h := helix_wide hx
  rw [gate, driftBy, T.Screw.Theory.zoom.map_shift, T.Screw.Theory.zoom.map_rot, rot_shiftT,
    ← rot_add, slip_time (wide_cove.axial _ h), slip_axial h]
  rfl

theorem steer_jac (hx : x ∈ bank) :
    Jac gate (driftBy t z x) = rotM (helix.b * t + z) * Jac gate x * (rotM z)ᵀ := by
  have e := jac_congr ((bank_cove.eventually hx).mono fun _ h => steer t z h)
  have n {y} (hy : y ∈ bank) := niceV_zoom.mpr (show HolAt gate y from ⟨_, gate_hol hy⟩)
  rw [Jac_comp (n (drift_bank t z hx)) (niceV_zoom.mpr (drift_hol t z)),
    Jac_comp (niceV_zoom.mpr (drift_hol _ _)) (n hx), drift_jac, drift_jac] at e
  rw [← e, mul_assoc, T.Screw.Theory.zoom.rot_right, mul_one]

end Travel

theorem on_step (hx : x ∈ bank) {j : K} (hj : IntK j) :
    freight (shiftT (j * standard.step) x) = freight x := by
  let t := j * standard.step
  have et : helix.a * t = j * Keel.short / Keel.size := by
    rw [mul_left_comm, mul_div_assoc, ← step_ratio, div_eq_inv_mul]
    rfl
  have ez : helix.b * t + 0 = j * Keel.angle := by
    rw [add_zero, mul_left_comm]
    change j * (-yaw * _) = _
    rw [neg_mul, yaw_step, neg_neg]
  obtain ⟨r, l⟩ := reach_gate hx
  change freight (shiftT t x) = _
  unfold freight chart
  simp only [show shiftT t x = driftBy t 0 x by rw [driftBy, rot_zero],
    steer _ _ hx, steer_jac _ _ hx, et, ez, rotM_zero, Matrix.transpose_one, mul_one]
  change (_ * _)ᵀ * Keel.core (Keel.screw j (gate x)) * _ = _
  rw [OuterBeforeAPI.screw _ r l j hj, Matrix.transpose_mul]
  let R := rotM (j * Keel.angle)
  have e (X) : Rᵀ * (R * X) = X := by rw [← mul_assoc, T.Screw.Theory.zoom.rot_left, one_mul]
  unfold R at e
  simp only [mul_assoc, e]

theorem freight_period (hx : x ∈ bank) {δ} (h : standard.Time δ) :
    freight (shiftT δ x) = freight x := by
  rcases h with ⟨z, k, rfl|⟨_, rfl⟩⟩
  · rw [Port.period, ← mul_assoc]
    exact on_step hx (k.mul floats.multiple_int)
  exact on_step hx k

/-! ## Holomorphic motion -/

abbrev Coord : Type := KV 4 × K × K

def swing (x : KV 4) : Set Coord :=
  disc width x ×ˢ (disc (s 271) 0 ×ˢ disc (s 350) 0)

def hour (q : Coord) := q.2.2 / standard.slow

def longitude (q : Coord) := helix.b * hour q + q.2.1
def turned (q : Coord) := rotM (longitude q)

def leave (x : KV 4) (q : Coord) := turned q *ᵥ (gate q.1 - gate x)

def push (x : KV 4) (q : Coord) : K × K × KV 3 :=
  (helix.a * hour q + leave x q 0, longitude q, ksp (leave x q))

variable {q : Coord}

theorem hour_small (hq : q ∈ swing x) :
    High (s 350 - (s 800 : ℝ)) (hour q) :=
  let h := mem_disc.mp hq.2.2
  ((sub_zero q.2.2 ▸ h : High (s 350) q.2.2)).div slow_price.low

theorem longitude_small (hq : q ∈ swing x) : High (s 271) (longitude q) := by
  have b : Price (s 800) helix.b := yaw_price.neg
  rw [longitude, mul_comm]
  refine ((hour_small hq).mul_price b |>.mono (by eprice [])).add ?_
  simpa only [sub_zero] using mem_disc.mp hq.2.1

theorem leave_small (hx : x ∈ bank) (hq : q ∈ swing x) : High width (leave x q) := by
  obtain ⟨p, l, g⟩ := mem_disc.mp (gate_disc hx hq.1)
  rw [leave, turned, rotM_mulVec]
  exact ⟨_, l, price_rot _ g⟩

theorem push_moves (hx : x ∈ bank) : MapsTo (push x) (swing x) Keel.moves := by
  intro q hq
  have g := leave_small hx hq
  refine ⟨?_, (longitude_small hq).mono (by eprice []),
    high_pi_iff.mpr fun _ => g.apply _⟩
  have h : High (s 350 - (s 800 : ℝ)) (push x q).1 := by
    rw [push]; dsimp only
    rw [mul_comm]
    exact ((hour_small hq).mul_price mild.a.price |>.mono (by karith)).add
      ((g.apply _).mono (by unfold width; eprice []))
  have r : Price (s 800) Keel.size := by kgrow []
  rw [mul_comm]
  exact (h.mul_price r).mono (by eprice [])

theorem path_push (hx : x ∈ bank) (hq : q ∈ swing x) :
    Keel.path (gate x) (push x q) = gate (driftBy (hour q) q.2.1 q.1) := by
  have e : rot (longitude q) (gate q.1) = rot (longitude q) (gate x) + leave x q := by
    rw [leave, turned, Matrix.mulVec_sub, rotM_mulVec, rotM_mulVec, add_sub_cancel]
  rw [steer _ _ (bank_cove.thick hx hq.1)]
  unfold driftBy
  change shiftT (_ + _) (rot (longitude q) (gate x)) + ktx _ _ =
    shiftT _ (rot (longitude q) (gate q.1))
  rw [e, shiftT, shiftT, ← ktx_add, add_zero, ksp_add, Pi.add_apply]
  congr 1
  karith

theorem motion (hx : x ∈ bank) :
    Hol (fun q => freight (driftBy (hour q) q.2.1 q.1)) (swing x) := by
  have hh : Hol hour (swing x) := by
    unfold hour
    simp only [div_eq_mul_inv]
    exact Hol.id.snd.snd.mul (Hol.const _)
  have z : Hol longitude (swing x) :=
    ((Hol.const _).mul hh).add Hol.id.snd.fst
  have r : Hol turned (swing x) := (hol_rotM 0).comp z (fun q h =>
    mem_disc.mpr (by rw [sub_zero]; exact (longitude_small h).mono (by eprice [])))
  have p : Hol (push x) (swing x) :=
    let l : Hol (leave x) (swing x) :=
      r.mulVecZ (((gate_hol hx).comp Hol.id.fst (fun _ h => h.1)).sub (Hol.const _))
    (((Hol.const _).mul hh).add (l.apply 0)).pair
      (z.pair (hol_pi_iff.mpr fun _ => l.apply _))
  obtain ⟨a, b⟩ := reach_gate hx
  have k := (OuterBeforeAPI.hol _ a b).comp p (push_moves hx)
  have j := (r.matMulZ ((holJac (gate_hol hx)).comp Hol.id.fst (fun _ h => h.1))).matMulZ
    (((hol_rotM 0).comp Hol.id.snd.fst (fun _ h =>
      disc_anti (by eprice []) h.2.1)).transposeZ)
  have g := (j.transposeZ.matMulZ k).matMulZ j
  exact g.congr fun q h => by
    rw [freight, chart, steer_jac _ _ (bank_cove.thick hx h.1)]
    dsimp only
    rw [path_push hx h]
    rfl

theorem freight_hol (hx : x ∈ bank) : Hol freight (disc width x) := by
  have m : MapsTo (fun y => (y, 0, 0)) (disc width x) (swing x) :=
    fun _ h => ⟨h, mem_disc_self, mem_disc_self⟩
  have t := (motion hx).comp (Hol.id.pair (Hol.const _)) m
  simpa only [hour, driftBy, zero_div, rot_zero, shiftT_zero] using t

/-! ## Estimates -/

theorem soft_pull : soft = helix.pull glow :=
  funext fun _ => by rw [soft, chart, T.Screw.Theory.jac]; rfl

theorem soft_toric (hx : x ∈ bank) : ToricAt soft x := soft_pull.symm ▸
  helix.pull_toric (glow_toric (helix_bank hx))
    (fun _ => glow_toric (bank_cove.time _ (helix_bank hx)))

theorem soft_rev (hx : x ∈ bank) : ReversibleAt soft x := soft_pull.symm ▸
  helix.pull_rev (glow_reversible (helix_bank hx))

theorem soft_cost (hx : x ∈ bank) : Price (0.8 * s 800) (soft x - glow x) := by
  have g := price_of_diff ((glow_cost hx).mono (show 0 ≤ 2*T.hVal by eprice []))
    (kerr_price (wide_lagoon.lower (bank_wide hx)))
  have e (c : T.Screw K) : c.pull glow x = c.pullToro glow x :=
    c.pull_toro (glow_toric hx) (fun _ => glow_toric (bank_cove.time _ hx))
  have e₁ := e 1
  rw [T.Screw.Theory.zoom.pull_one] at e₁
  rw [soft_pull, e, e₁, T.Screw.pullToro, T.Screw.pullToro]
  have p := T.Screw.Theory.roll_close helix_close (bank_space hx)
  have l := T.Screw.Theory.roll_price mild (bank_space hx)
  have r := price_of_diff ((show Price _ ((1 : T.Screw K).roll x - helix.roll x) by
    rw [← neg_sub]; exact p.neg).mono (show 0 ≤ 0.8 * (s 800 : ℝ) by eprice [])) l
  rw [← sub_add_sub_cancel _ (((1:T.Screw K).roll x)ᵀ * glow x * helix.roll x),
    ← sub_mul, ← sub_mul, ← Matrix.transpose_sub, ← mul_sub]
  exact (((p.transposeZ.mul g).mul l).mono (by karith)).add
    (((r.transposeZ.mul g).mul p).mono (by karith))

theorem compared (hx : x ∈ bank) : Price (1.99 * s 800) (freight x - soft x) := by
  have e : chart gate Faro.pilot.g x = soft x :=
    (chart_comp ⟨_, slip_hol (helix_wide hx)⟩ ⟨_, helix_hol⟩ _).trans
      (chart_congr .rfl (slip_pilot (helix_bank hx)))
  rw [← e]
  exact chart_cost (gate_jac hx)
    (OuterBeforeAPI.near _ (reach_gate hx).1 0 (Nat.zero_le _) 0 .zero)

theorem variation (hx : x ∈ bank) (t z : K) : Price (1.99 * s 800)
    (freight (shiftT t (rot z x)) - rotM z * freight x * (rotM z)ᵀ) := by
  have a := bank_cove.axial z hx
  have h := compared (bank_cove.time t a)
  rw [(soft_toric a).time, (soft_toric hx).axial] at h
  refine h.sub_trans ?_
  rw [← neg_sub, ← sub_mul, ← mul_sub]
  exact ((((price_rotM z).mul (compared hx)).mul
    (price_rotM z).transposeZ).mono (by karith)).neg

theorem lagoon : Lagoon bank :=
  ⟨bank_cove, fun _ h => wide_lagoon.lower (bank_wide h),
   fun _ h => wide_lagoon.upper (bank_wide h)⟩

theorem equator_soft (hx : polar x ∈ bank) (he : x 3 = 0)
    (i : Fin 4) (hi : i ≠ 2) : chart polar soft x 2 i = 0 := by
  let d (j : Fin 4) : K := if j = 2 then 1 else -1
  let m := Matrix.diagonal d
  have v (y) : m *ᵥ y = polarRev y := by
    funext j
    unfold m
    rw [Matrix.mulVec_diagonal]
    fin_cases j <;> simp [d, polarRev]
  have a : chart m.mulVec (chart polar soft) x = chart polar soft x :=
    chart_square (holMul _) (hol_rev.atZ .univ) (polar_holAt _) (polar_holAt _)
      (.of_forall (fun _ => by rw [v, polar_polarRev])) (reversible_iff.mp (soft_rev hx))
  have b : chart polar soft (polarRev x) = chart polar soft x := by
    rw [polarRev, show -x 3 = x 3 by rw [he, neg_zero]]
    exact polar_indep lagoon hx (fun _ => soft_toric) ..
  have j := congrArg (fun n : KMat 4 4 => n 2 i) a
  beta_reduce at j
  rw [chart, v, b, jac_mul] at j
  simp only [m, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul] at j
  rw [show d 2 = 1 by rfl, show d i = -1 from ite_eq_right hi] at j
  karith [j]

theorem equator (hx : polar x ∈ bank) (he : x 3 = 0) (hr : Price 0 (x 2))
    (i : Fin 4) (hi : i ≠ 2) :
    Price (1.99 * s 800) (chart polar freight x 2 i) := by
  have h := (chart_cost (polar_jac hr) (compared hx)).entry 2 i
  rwa [Matrix.sub_apply, equator_soft hx he i hi, sub_zero] at h

theorem difference (hx : x ∈ bank) : Price (0.8 * s 800) (freight x - glow x) :=
  ((compared hx).mono (by eprice [])).sub_trans (soft_cost hx)

theorem kerr_cost (hx : x ∈ bank) : Price (2*T.hVal) (freight x - kerr x) :=
  ((difference hx).mono (by eprice [])).sub_trans (glow_cost hx)

theorem det (hx : x ∈ bank) : Low 0 (freight x).det :=
  low_det_stable (kerr_price (lagoon.lower hx)) (kerr_low (lagoon.lower hx))
    ((kerr_cost hx).high height_price_pos)

open Screen (schwarz)

theorem cost_jet (hx : x ∈ bank) {j : ℕ} (hj : j ≤ 2) {v} (hv : Price 0 v) :
    Price (s 281) (iterZ j (fun x => freight x - schwarz 1 x) x v) := by
  have a := freight_hol hx
  have b := kerr_hol (lagoon.lower hx)
  have d {y} (h : y ∈ disc 0 x) : 2.2 ≤ srad y := by
    karith [wide_lower (bank_wide hx), (abs_le.mp (small (high_srad h))).1]
  have g := schwarz_hol (d mem_disc_self) (show ExactPrice 0 _ by
    kgrow [lagoon.upper hx, lagoon.lower hx])
  rw [HolAt.iterZ_sub ⟨_, a⟩ ⟨_, g⟩]
  have l := (a.sub (b.mono (disc_anti Crest.width_pos.le))).price_iterZ_disc'
    (fun _ h => kerr_cost (lagoon.thick hx h)) mem_disc_self j hv
  have r := (b.sub g).price_iterZ_disc' (fun _ h => price_bl_change (d h))
    mem_disc_self j hv
  rw [HolAt.iterZ_sub ⟨_, a⟩ ⟨_, b⟩] at l
  rw [HolAt.iterZ_sub ⟨_, b⟩ ⟨_, g⟩] at r
  exact (l.mono (by unfold width; eprice [hj])).sub_trans (r.mono (by eprice []))

theorem lands_near (hx : x ∈ bank) : standard.shed =ᶠ[nhdsZ x] freight :=
  (lagoon.eventually hx).mono fun _ => lands

theorem far_jet (hx : x ∈ bank) (hb : 3.19 ≤ srad x)
    {j : ℕ} (hj : j ≤ s 210) {v} (hv : Price 0 v) :
    Price (2*T.hVal) (iterZ j (standard.shed - kerr) x v) := by
  have a := freight_hol hx
  have b := glow_hol hx
  have c := kerr_hol (lagoon.lower hx)
  rw [iterZ_congr ((lands_near hx).sub (EventuallyEq.refl _ kerr))]
  change Price _ (iterZ j (fun y => freight y - kerr y) x v)
  rw [HolAt.iterZ_sub ⟨_, a⟩ ⟨_, c⟩]
  have l := (a.sub b).price_iterZ_disc' (fun _ h => difference (lagoon.thick hx h))
    mem_disc_self j hv
  rw [HolAt.iterZ_sub ⟨_, a⟩ ⟨_, b⟩] at l
  refine (l.mono (by unfold width; eprice [hj])).sub_trans ?_
  rw [← HolAt.iterZ_sub ⟨_, b⟩ ⟨_, c⟩]
  exact glow_jet hx ⟨hb, by karith [bank_upper hx]⟩ j hj v hv

end Hold

namespace Survey
open scoped VacuumCollapse.Extensions.Matrix

/-! ## Taking the estimates to the real scale -/

open Set Filter Ax
open scoped ContDiff Topology Gear
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def square (x : V 4) : Mat 4 4 := Matrix.of fun i j => x i * x j

def schwarz (x : V 4) :=
  let u := 2 * 1 * (srad x)⁻¹
  eta 4 + u • square dt + (u / (1-u)) • square (dr x)

theorem schwarz_time (x : V 4) (t : ℝ) :
    schwarz (shiftT t x) = schwarz x := by
  simp only [schwarz, dr, srad_shiftT]
  rw [shiftT, sp_tx]

open ZoomCalc.DrawsAt in
theorem schwarz_draw [Zoom] {x : KV 4} (hx : 2 < AxK.srad x) :
    DrawsAt (Screen.schwarz 1) schwarz x := by
  have e : DrawsAt (fun _ => keta 4) (fun _ => eta 4) x := by
    refine matrix (fun i j => ?_)
    simp only [keta, eta, Matrix.diagonal_apply]
    split
    · split
      · exact one.neg
      · exact one
    · exact zero
  have p : 0 < AxK.srad x := by karith [hx]
  have d := DrawsAt.id.castDr p
  have h : DrawsAt (fun _ => AxK.dt) (fun _ => dt) x :=
    cast4 one zero zero zero
  have u := ((DrawsAt.const (.ofNat 2)).mul one).mul ((DrawsAt.id.castRadius p).inv p.ne')
  have n : 1 - 2 * 1 * (AxK.srad x)⁻¹ ≠ 0 := by
    rw [mul_one, ← div_eq_mul_inv]
    exact (sub_pos.mpr ((div_lt_one p).mpr hx)).ne'
  refine (e.add (u.smul (matrix (fun i j => (h.apply i).mul (h.apply j))))).add
    ((u.div (one.sub u) n).smul (matrix (fun i j => (d.apply i).mul (d.apply j))))

theorem reads_iter [Zoom] [TransferTheory] {f : Pot} {g : Hy (V 4 → Mat 4 4)}
    {x : KV 4} {y : Hy (V 4)} (l : 2 < AxK.srad x)
    (h : DrawsAt f g x) (r : Reads x y)
    {j : ℕ} {v} {w : Hy (Fin j → V 4)} (rw' : Reads v w) :
    Reads (iterZ j (f - Screen.schwarz 1) x v)
      (iteratedFDeriv ℝ j (g - schwarz) y w) := by
  obtain ⟨_, a, b, c⟩ := h.sub (schwarz_draw l)
  exact b.reads_iterZ c a r rw'

theorem wrap_real (x : ℝ) {p} (h : 0 < p) : ∃ z : ℤ, |x + z * p| ≤ p := by
  obtain ⟨z, g, _⟩ := existsUnique_add_zsmul_mem_Ioc h x 0
  rw [zsmul_eq_mul, zero_add] at g
  exact ⟨_, by rw [abs_of_pos g.1]; exact g.2⟩

variable [Request] [Design] [Block]

abbrev precision : ℝ := 1.9 * s 800

section
variable [Morn] [Shed] [Bell] [AlmanacTables] [UIdx]

structure Repeat : Prop where
  pos : 0 < period
  same : ∀ x, 0 < srad x → ∀ i : ℤ, Shed.g (shiftT (i * period) x) = Shed.g x

/-- Compact window for a period of the shed. -/
def box := {x | x ∈ Shed.bay ∧ |x 0| ≤ period}

def Close (x : V 4) (j : ℕ) : Prop :=
  ∀ v : Fin j → V 4, ‖v‖ ≤ 2 →
    ‖iteratedFDeriv ℝ j (Shed.g - schwarz) x v‖ ≤ d ^ (s 280 : ℝ)

def Even (x : V 4) (t z : ℝ) : Prop :=
  ‖Shed.g (shiftT t (rot z x)) - rotM z * Shed.g x * (rotM z)ᵀ‖ ≤ d ^ precision

def Cross (x : V 4) : Prop :=
  ∀ i, i ≠ 2 → |Coord.pullback polar Shed.g x 2 i| ≤ d ^ precision

/-- Real supplies for all late ports. -/
structure Sample : Prop extends Repeat where
  det : ∀ x ∈ Shed.bay, d ≤ |(Shed.g x).det|
  close : ∀ x ∈ Shed.bay, ∀ j ≤ 2, Close x j
  even : ∀ x ∈ Shed.bay, ∀ t z, Even x t z
  cross : ∀ x, polar x ∈ Shed.bay → x 3 = 0 → |x 2| ≤ 6 → Cross x

variable {x : V 4}

namespace Repeat

omit [Morn] in
theorem of_single (p : 0 < period) (h : ∀ x, 0 < srad x → Shed.g (shiftT period x) = Shed.g x) :
    Repeat := by
  refine ⟨p, fun x l i => ?_⟩
  have e : Function.Periodic (fun t => Shed.g (shiftT t x)) period :=
    fun t => by beta_reduce; rw [add_comm, shiftT_add, h _ (by rwa [srad_shiftT])]
  simpa only [zero_add, shiftT_zero] using e.int_mul i 0

theorem fit (r : Repeat) (h : x ∈ Shed.bay) : ∃ i : ℤ, shiftT (i * period) x ∈ box :=
  let ⟨_, b⟩ := wrap_real (x 0) r.pos
  ⟨_, Paint.bay_shift h _, b⟩

theorem access (r : Repeat) (h : x ∈ Shed.bay) : Access Shed.g box x := by
  obtain ⟨i, f⟩ := r.fit h
  rw [shiftT_eq_add_smul] at f
  refine ⟨_, f, (continuous_srad.continuousAt.eventually (lt_mem_nhds h.1)).mono (fun y l => ?_)⟩
  beta_reduce
  rw [← shiftT_eq_add_smul, r.same y l]

omit [Morn] in
theorem jet (r : Repeat) (h : 0 < srad x) (i : ℤ) (j : ℕ) :
    iteratedFDeriv ℝ j (Shed.g - schwarz) x =
      iteratedFDeriv ℝ j (Shed.g - schwarz) (shiftT (i * period) x) := by
  have e : (Shed.g - schwarz) =ᶠ[𝓝 x]
      (fun y => (Shed.g - schwarz) (y + (i * period) • dt)) := by
    refine (continuous_srad.continuousAt.eventually (lt_mem_nhds h)).mono (fun y l => ?_)
    beta_reduce
    rw [← shiftT_eq_add_smul, Pi.sub_apply, Pi.sub_apply, r.same y l, schwarz_time]
  rw [(e.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_comp_add_right, shiftT_eq_add_smul]

theorem even (r : Repeat) (g : ∀ y ∈ box, ∀ t z, |t| ≤ period → |z| ≤ 2*Real.pi → Even y t z)
    (h : x ∈ Shed.bay) (t z : ℝ) : Even x t z := by
  obtain ⟨i, f⟩ := r.fit h
  obtain ⟨j, hj⟩ := wrap_real (t - i * period) r.pos
  obtain ⟨k, hk⟩ := wrap_real z (show 0 < 2*Real.pi by positivity)
  have a := g _ f _ _ hj hk
  have e : rotM (z + k * (2*Real.pi)) = rotM z := by
    simp only [rotM, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [Even, r.same _ h.1, rot_shiftT, ← rotM_mulVec, e, rotM_mulVec, ← shiftT_add,
    show (t - i * period + j * period + i * period) = j * period + t by karith,
    shiftT_add, r.same _ (by rw [srad_shiftT, srad_rot]; exact h.1)] at a
  exact a

theorem cross (r : Repeat)
    (g : ∀ y, polar y ∈ box → y 3 = 0 → |y 2| ≤ 6 → |y 1| ≤ 2*Real.pi → Cross y)
    (h : polar x ∈ Shed.bay) (e : x 3 = 0) (b : |x 2| ≤ 6) : Cross x := by
  obtain ⟨i, f⟩ := r.fit h
  obtain ⟨k, hk⟩ := wrap_real (x 1) (show 0 < 2*Real.pi by positivity)
  let y := Ax.shiftZ (k * (2*Real.pi)) (shiftT (i * period) x)
  have p : polar y = shiftT (i * period) (polar x) := by
    rw [← polar_shiftT]
    simp only [polar_eq, y, Ax.shiftZ, vec4_0, vec4_1, vec4_2, vec4_3,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have j : polarJac y = polarJac x := by
    simp only [polarJac, y, Ax.shiftZ, vec4_1, vec4_2, vec4_3,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rfl
  intro m hm
  have a := g y (by rwa [p]) e b hk m hm
  rw [Coord.pullback, p, r.same _ h.1, jacmat_polar, j] at a
  rwa [Coord.pullback, jacmat_polar]

end Repeat
end

omit [Request] [Design] [Block] in
theorem reads_even [Zoom] [Gear] {f : Pot} {g : Hy (V 4 → Mat 4 4)}
    {x : KV 4} {y : Hy (V 4)} {t z : K} {u v : Hy ℝ}
    (hx : Reads x y) (ht : Reads t u) (hz : Reads z v)
    (h : DrawsAt f g x) (d : DrawsAt f g (AxK.shiftT t (AxK.rot z x))) :
    Reads (f (AxK.shiftT t (AxK.rot z x)) - AxK.rotM z * f x * (AxK.rotM z)ᵀ)
      (g (shiftT u (rot v y)) - rotM v * g y * (rotM v)ᵀ) := by
  have a := AxK.model_shiftT trivial (ht.pair (AxK.model_rot trivial (hz.pair hx)))
  have b := AxK.model_rotM trivial hz
  have c : Reads (AxK.rotM z)ᵀ (rotM v)ᵀ := fun i j => b.entry j i
  exact (d.reads a).sub ((b.matMul (h.reads hx)).matMul c)

section
open G Wave Hold
open scoped Hold.Here

attribute [local instance] Paint.shed Shoal.aurora Faro.beacon
variable [Morn] [Iris] [Iris.Mass] [Keel] [Seat] [Outer] [Bell] [AlmanacTables] [Here]

theorem clock_cycle : Ev Repeat :=
  let h := DriftTime.floats
  ((Reads.zero.ev_lt h.reads_period h.period_pos).and Paint.raw_period).mono
    (fun ⟨p, e⟩ => Repeat.of_single p e)

variable {x : Hy (V 4)}

theorem at_box (h : Ev (x ∈ box)) : ∃ a ∈ Warp.bank, Reads a x := by
  have m : Moderate ‖x‖ := (DriftTime.floats.reads_period.moderate.add (Moderate.const 5)).of_bound
    (.of_le (.of_forall (norm_nonneg _)) ((clock_cycle.and h).mono fun ⟨r, b, l⟩ => by
      rw [← tx_sp x, norm_tx, Real.norm_eq_abs]
      change _ ≤ period + 5
      exact max_le (by karith [l]) ((norm_le_rad _).trans (b.2.2.trans (by karith [r.pos])))))
  obtain ⟨a, r⟩ := m.exists_norm_value (A := KV 4)
  exact ⟨_, Paint.bay_reads r h.left, r⟩

private theorem test_det : Ev (∀ x ∈ box, d ≤ |(Shed.g x).det|) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun h => ?_
  obtain ⟨a, b, r⟩ := at_box h
  have p := ((draw b).det.reads r).abs
  have g := (T.mon_reads 1).ev_lt p (by kgrow [det b])
  exact g.mono fun l => (Real.rpow_one d) ▸ l.le

private theorem test_close (h : Ev (x ∈ box)) (j : ℕ) (hj : j ≤ 2) : Ev (Close x j) := by
  obtain ⟨a, b, r⟩ := at_box h
  refine ev_forall.mpr fun v => ev_imp.mpr fun l => ?_
  have m : Moderate ‖v‖ :=
    (Moderate.const 2).of_bound (.of_le (.of_forall (norm_nonneg _)) l)
  obtain ⟨w, e⟩ := m.exists_norm_value (A := Fin j → KV 4)
  have p : Cart.size w ≤ 2 := e.size.le (.ofNat 2) l
  have p₀ : 0 ≤ Cart.size w := Reads.zero.le e.size (.of_forall (norm_nonneg _))
  have q : Price 0 (Cart.size w) := by kgrow [p₀, p]
  have z := cost_jet b hj (e.price_norm_iff.mpr (e.size.price_iff.mp q))
  have f := reads_iter (by karith [lagoon.lower b]) (draw b) r e
  exact (f.price_norm_raw_iff.mp z (s 280) (by eprice [])).mono fun u => by
    rw [stepR_eq, Block.zoom_eps] at u; exact u.le

private theorem test_even : Ev (∀ x ∈ box, ∀ t z, |t| ≤ period → |z| ≤ 2*Real.pi → Even x t z) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun h => ev_forall.mpr fun u => ev_forall.mpr fun v =>
    ev_imp.mpr fun f => ev_imp.mpr fun g => ?_
  obtain ⟨a, b, r⟩ := at_box h
  obtain ⟨t, ht⟩ := Moderate.exists_value (x := u)
    (DriftTime.floats.reads_period.moderate.of_bound
      (.of_abs_le (f.mono (fun l => l.trans (le_abs_self period)))))
  obtain ⟨z, hz⟩ := Moderate.exists_value (x := v)
    ((Moderate.const (2*Real.pi)).of_bound (.of_abs_le (g.mono fun h => h.trans (le_abs_self _))))
  have l := reads_even r ht hz (draw b) (draw (drift_bank t z b))
  exact (l.price_norm_raw_iff.mp (variation b t z) precision
    (by unfold precision; eprice [])).mono fun k => by
      rw [stepR_eq, Block.zoom_eps] at k
      exact k.le

private theorem test_cross :
    Ev (∀ x, polar x ∈ box → x 3 = 0 → |x 2| ≤ 6 → |x 1| ≤ 2*Real.pi → Cross x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun b => ev_imp.mpr fun y => ev_imp.mpr fun u =>
    ev_imp.mpr fun v => ?_
  have m : Moderate ‖x‖ :=
    (DriftTime.floats.reads_period.moderate.add (Moderate.const 9)).of_bound
      (.of_le (.of_forall (norm_nonneg _)) (by
        filter_upwards [b, y, u, v, clock_cycle] with i h e j k c
        change _ ≤ period + 9
        refine (pi_norm_le_iff_of_nonneg (by karith [c.pos])).mpr fun l => ?_
        rw [Real.norm_eq_abs]
        fin_cases l
        · exact h.2.trans (by karith)
        · exact k.trans (by karith [c.pos, Real.pi_le_four])
        · exact j.trans (by karith [c.pos])
        · change |x 3| ≤ _
          rw [e, abs_zero]
          karith [c.pos]))
  obtain ⟨a, r⟩ := m.exists_norm_value (A := KV 4)
  have d : DrawsAt AxK.polar polar a := DrawsAt.id.castPolar
  have h := Paint.bay_reads (d.reads r) b.left
  have z := (Paint.drawChart d (polar_holAt _) (draw h)).reads r
  have f : |a 2| ≤ 6 := (r.apply 2).abs.le (.ofNat _) u
  refine eventually_all.mpr fun i => ev_imp.mpr fun hi => ?_
  have t := equator h ((r.apply 3).eq .zero y) (by kgrow [f]) i (hi.exists_point.choose_spec)
  exact ((z.entry 2 i).abs.ev_lt (T.mon_reads precision)
    (by unfold precision; kgrow [t])).mono le_of_lt

theorem sample : Ev Sample := by
  have c : Ev (∀ x ∈ box, ∀ j ≤ 2, Close x j) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun h =>
      (eventually_all_finite (finite_Iic _)).mpr (test_close h)
  filter_upwards [clock_cycle, test_det, c, test_even, test_cross] with i r d c e q
  exact ⟨r,
    fun x h => by
      obtain ⟨j, u⟩ := r.fit h
      have a := d _ u
      rwa [r.same _ h.1] at a,
    fun x h k hk v hv => by
      obtain ⟨j, u⟩ := r.fit h
      rw [r.jet h.1 j]
      exact c _ u k hk _ hv,
    fun _ h => r.even e h,
    fun _ h => r.cross q h⟩
end

section
open Paint

theorem compact_box [Bell] [AlmanacTables] [Morn] [Morn.Ready] : Ev (IsCompact box) := by
  filter_upwards [bay_base, finish] with i b f
  apply (isCompact_closedBall (0 : V 4) (max period 5)).of_isClosed_subset
  · let U := {x : V 4 | srad x ∈ Icc 3 4.36}
    have cr : ContinuousOn riseR U := fun x h => by
      have p : 0 < srad x := lt_of_lt_of_le (by karith) h.1
      have k : ContinuousAt Paint.dir x :=
        (continuous_srad.continuousAt.inv₀ p.ne').smul (contDiff_sp (m := ∞)).continuous.continuousAt
      have t := (f.cd _ (dir_unit p)).continuousAt.comp (f := Paint.dir) k
      exact t.continuousWithinAt
    have e : Shed.bay = {x | x ∈ U ∧ 3 + riseR x + 12*d^width ≤ srad x} :=
      Set.ext fun x => ⟨fun h => ⟨⟨b x h, h.2.2⟩, h.2.1⟩,
        fun h => ⟨lt_of_lt_of_le (by karith) h.1.1, h.2, h.1.2⟩⟩
    have k : IsClosed Shed.bay :=
      e.symm ▸ (isClosed_Icc.preimage continuous_srad).isClosed_le
        ((continuousOn_const.add cr).add continuousOn_const) continuous_srad.continuousOn
    exact k.isClosed_le (continuous_apply 0).abs.continuousOn continuousOn_const
  · rintro x ⟨g, h⟩
    rw [mem_closedBall_zero_iff, ← tx_sp x, norm_tx]
    exact max_le_max h ((norm_le_rad _).trans (g.2.2.trans (by karith)))

open G Wave Hold
open scoped Hold.Here
attribute [local instance] Paint.shed Shoal.aurora Faro.beacon

theorem cargo [Morn] [Iris] [Iris.Mass] [Keel] [Seat] [Outer]
    [Bell] [AlmanacTables] [Here] (h : Ev Shed.RawOK) :
    Cargo Shed.g box where
  compact := compact_box
  smooth := h.mono fun g x b => (g.metric x b.1).contDiffAt
  start x hx j := by
    obtain ⟨_, m, r⟩ := at_box hx
    obtain ⟨_, s, _, t⟩ := draw m
    exact (t s.mem r j).2
end
end Survey

/-! ## From block to stage

We now obtain the full estimates in `Shed.Safe`. We can use the real
estimates for a number of the bounds since the estimates in K at
startup (quoted as prices) were done with some margin throughout the
compact windows.

For late ports we pass up real working bounds again, without having to
propagate exact Price statements or holomorphic-width bounds directly
between different zooms.
-/

open scoped Gear
open AxK Set Filter

variable [Request] [Design] [Block]

namespace Port
variable [Zoom] [Morn] [Shed] [Bell] [AlmanacTables]

structure ReadyShed (p : Port) : Prop extends p.Sound where
  raw : Ev (p.atWorld Shed.RawOK)
  finish : Ev (p.atWorld Paint.Finish)
  sample : Ev (p.atWorld Survey.Sample)
  draws : ∀ x ∈ p.bay, DrawsAt p.shed (p.atWorld Shed.g) x
  motion : ∀ x ∈ p.bay,
    Hol (fun q : KV 4 × K × K => p.shed (shiftT (q.2.2 / p.slow) (rot q.2.1 q.1)))
      (disc p.w x ×ˢ (disc p.azimuth 0 ×ˢ disc p.delay 0))
  early : p.dw = 1 → ∀ x ∈ p.bay, ∀ δ, p.Time δ → p.shed (shiftT δ x) = p.shed x

end Port

/-- Supplies in block. -/
class Shed.Commission [Morn] [Shed] [Bell] [AlmanacTables] : Prop
    extends standard.ReadyShed where
  cargo : Cargo Shed.g Survey.box
  lit : ∀ x ∈ standard.bay, srad x ≤ 3.99 →
    Price (0.7 * s 800) (standard.shed x - Morn.lit x)
  far : ∀ x, srad x ∈ Set.Icc 3.2 4.35 → ∀ j ≤ s 210, ∀ v, Price 0 v →
    Price (2 * T.hVal) (iterZ j (standard.shed - kerr) x v)

namespace Hold
open G Wave Warp Shoal
open scoped Here

attribute [local instance] Paint.shed Shoal.aurora Faro.beacon

variable [Morn] [Iris] [Iris.Mass] [Keel] [Seat] [Outer]
  [Bell] [AlmanacTables] [Here] {x : KV 4}

theorem bay (hx : x ∈ standard.bay) : x ∈ bank := by
  obtain ⟨l, h, u⟩ := hx
  rw [standard_height (frame l), standard_gap] at h
  exact bank_intro l (by karith [u]) (by
    change 3 + rise x + 13 * κ ≤ _ at h
    unfold level
    karith [h, show 0 < κ from mon_pos _])

theorem sound : standard.Sound := persists_sound.early

theorem far_bay (hx : srad x ∈ Icc 3.2 4.35) : x ∈ standard.bay := by
  have l : 0 < srad x := by karith [hx.1]
  exact ⟨l, by karith [hx.1, (sound.height_interval _ (dot_dir l)).2, sound.small, sound.gap_small],
    hx.2⟩

theorem commission [Canvas.API] [CurvatureAPI] [Moored] : Shed.Commission where
  toSound := sound
  raw := Paint.raw
  sample := Survey.sample
  finish := Paint.finish
  cargo := Survey.cargo Paint.raw
  draws _ h := (draw (bay h)).congr (lands_near (bay h))
  motion x h := by
    rw [Port.w, Port.azimuth, Port.delay, show standard.dw = 1 from rfl,
      one_mul, one_mul, one_mul]
    have k := motion (bay h)
    exact k.congr fun _ hy =>
      (lands (drift_bank _ _ (lagoon.thick (bay h) hy.1))).symm
  early _ x h δ hd := by
    rw [lands (bay h), lands (lagoon.time _ (bay h))]
    exact freight_period (bay h) hd
  lit x h b := by
    rw [lands (bay h), ← glow_lit (bay h) (by karith [b])]
    exact (difference (bay h)).mono (by eprice [])
  far _ h _ hj _ hv := far_jet (bay (far_bay h)) (by karith [h.1]) hj hv

end Hold

namespace Port
open Shoal

variable [Gear] [Morn] [Bell] [AlmanacTables] [Zoom] {p : Port} {x y : KV 4}

namespace Sound

def crest (p : Port) (x : KV 4) := p.height (sdir x)

def Room (p : Port) (x : KV 4) : Prop :=
  0 < srad x ∧ 3 + crest p x + 12 * p.gap < srad x ∧ srad x < 4.36

theorem lower (h : p.Sound) (hx : x ∈ p.bay) : 3 ≤ srad x := by
  karith [hx.2.1, (h.height_interval _ (dot_dir hx.1)).1, h.gap_pos]

omit [Gear] in
theorem has_room (h : p.Sound) (hx : x ∈ p.bay) : Room p x :=
  ⟨hx.1, by unfold crest; karith [hx.2.1, h.gap_pos], by karith [hx.2.2]⟩

theorem reads_crest (h : p.Sound) {v : Hy (V 4)} (hx : 0 < srad x) (r : Reads x v) :
    Reads (crest p x) (p.atWorld Paint.riseR v) :=
  h.model (frame hx) ((DrawsAt.id.castDir hx).reads r)

theorem takes (h : p.Sound) {v : Hy (V 4)} (hx : Room p x) (r : Reads x v) :
    Ev (v ∈ p.atWorld Shed.bay) :=
  let u := model_srad trivial r
  .and (Reads.zero.ev_lt u hx.1)
    (.and (((((Reads.ofNat _).add (h.reads_crest hx.1 r)).add
      ((Reads.ofNat _).mul h.reads_gap)).ev_lt u hx.2.1).mono le_of_lt)
      ((u.ev_lt (readsScientific ..) hx.2.2).mono le_of_lt))

theorem room_disc (h : p.Sound) (w : p.dw = 0) (hx : x ∈ p.bay) (hy : y ∈ disc 0 x) :
    Room p y := by
  have l : Low 0 (srad x) := by kgrow [h.lower hx]
  have m := h.hol _ (frame hx.1)
  rw [azimuth, w, zero_mul] at m
  have g : Hol (crest p) (disc 0 x) :=
    m.comp (hol_dir l) (fun _ => high_dir l le_rfl)
  have t {z} (hz : z ∈ disc 0 x) : Price 0 (crest p z) := by
    have u := h.height_interval _ (dot_dir (positive (low_disc l hz)))
    unfold crest
    kgrow [u.1, u.2]
  have e := g.high_sub_disc (fun _ h => t h) hy mem_disc_self (mem_disc.mp hy)
  rw [add_zero, sub_zero] at e
  have d := high_srad hy
  have b := h.gap_cost.low
  rw [Port.w, w, zero_mul] at b
  have k := (e.sub d).abs_lt b
  rw [abs_of_pos h.gap_pos] at k
  exact ⟨positive (low_disc l hy), by
    have i : 3 + crest p x + 13 * p.gap ≤ srad x := hx.2.1
    karith [i, (abs_lt.mp k).2], by karith [hx.2.2, (abs_le.mp (Shoal.small d)).2]⟩

omit [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables] in
theorem rot_small (hx : Price 0 (srad x)) {q : ℝ} {z : K} (hq : 0 ≤ q) (hz : z ∈ disc q 0) :
    rot z x ∈ disc q x := by
  let u := -(x 0)
  have p : Price 0 (shiftT u x) := Price.ktx
    (by rw [show x 0 + u = 0 from add_neg_cancel _]; exact .zero) (price_srad_iff.mp hx)
  have k : Hol (fun z => rot z (shiftT u x)) (disc 0 0) := by
    have t := (hol_rot 0).comp (Hol.id.pair (Hol.const (shiftT u x))) (U := disc 0 0)
      (fun _ h => ⟨h, trivial⟩)
    exact t
  have t := k.high_sub_disc (fun _ _ => price_rot _ p)
    (disc_anti hq hz) mem_disc_self (mem_disc.mp hz)
  rw [zero_add, sub_zero, rot_zero, rot_shiftT, shiftT_eq_add_smul, shiftT_eq_add_smul,
    add_sub_add_right_eq_sub] at t
  exact t

theorem moves (h : p.Sound) (w : p.dw = 0) (hx : x ∈ p.bay) (hy : y ∈ disc 0 x)
    {t z : K} (ht : t ∈ disc 0 0) (hz : z ∈ disc 0 0) :
    shiftT (t/p.slow) (rot z y) ∈ disc 0 x := by
  have r := price_of_diff (high_srad hy).price
    (show Price 0 (srad x) by kgrow [h.lower hx, hx.2.2])
  have u := h.slow_cost.low
  rw [w, zero_mul] at u
  rw [mem_disc, sub_zero] at ht
  rw [mem_disc, shiftT_eq_add_smul, add_sub_right_comm]
  exact (((mem_disc.mp (rot_small r le_rfl hz)).sub_trans hy)).add
    (((ht.div u).smul_price price_dt).mono (by karith))

end Sound

variable [Shed]

theorem sound_ready (h : p.Sound) (w : p.dw = 0)
    (f : Ev (p.atWorld Paint.Finish)) (k : Ev (p.atWorld Shed.RawOK))
    (s : Ev (p.atWorld Survey.Sample))
    (l : Cargo.Light (p.atWorld Shed.g) (p.atWorld Survey.box)) : p.ReadyShed := by
  have r {x} (hx : x ∈ p.bay) : RateZ (p.atWorld Shed.g) (disc 0 x) 0 0 :=
    l.rateZ fun _ hy _ t => ((h.takes (h.room_disc w hx hy) t).and s).mono
      (fun ⟨a, b⟩ => letI : UIdx := p.world; b.toRepeat.access a)
  refine ⟨h, k, f, s, fun x hx => ⟨_, ⟨0, subset_rfl⟩, (r hx).tame.models_shadowZ, (r hx).tame⟩,
    fun x hx => ?_, fun g => (zero_ne_one (w.symm.trans g)).elim⟩
  let V := disc 0 x ×ˢ (disc 0 (0:K) ×ˢ disc 0 (0:K))
  have m : Hol (fun q => q.2.2 / p.slow) V := by
    simp only [div_eq_mul_inv]
    exact Hol.id.snd.snd.mul (Hol.const _)
  have a := (hol_rot 0).comp (Hol.id.snd.fst.pair Hol.id.fst) (U := V)
    (fun _ e => ⟨e.2.1, trivial⟩)
  have b := hol_shiftT.comp (m.pair a) (mapsTo_univ _ _)
  have d : Hol p.shed (disc 0 x) := (r hx).hol_shadowZ
  have g := d.comp b (fun _ e => h.moves w hx e.1 e.2.2 e.2.1)
  rw [Port.w, azimuth, delay, w, zero_mul, zero_mul, zero_mul]
  exact g

namespace ReadyShed

variable (h : p.ReadyShed) {v : Hy (V 4)}
include h

theorem takes (hx : x ∈ p.bay) (r : Reads x v) : Ev (v ∈ p.atWorld Shed.bay) :=
  h.toSound.takes (h.has_room hx) r

omit [Bell] [AlmanacTables] [Shed] h in
theorem bay_shift (hx : x ∈ p.bay) (t : K) : shiftT t x ∈ p.bay := by
  have e : sdir (shiftT t x) = sdir x := by rw [sdir, srad_shiftT, ksp_shiftT]; rfl
  rwa [bay, mem_ofPred_eq, srad_shiftT, e]

theorem bay_rot (hx : x ∈ p.bay) (z : K) : rot z x ∈ p.bay := by
  have r := Reads.rep x
  have a := model_rot trivial ((Reads.rep z).pair r)
  have e : p.height (sdir (rot z x)) = p.height (sdir x) :=
    (h.reads_crest (show 0 < srad (rot z x) by rw [srad_rot]; exact hx.1) a).eq (h.reads_crest hx.1 r)
      (((h.takes hx r).and h.finish).mono fun ⟨b, f⟩ =>
        letI : UIdx := p.world; Paint.rise_axial f b.1 _)
  rwa [bay, mem_ofPred_eq, srad_rot, e]

theorem det (hx : x ∈ p.bay) : (p.shed x).det ≠ 0 := by
  have d := ((h.draws x hx).det.reads (Reads.rep x)).abs
  have t : Reads (p.pow 1) (p.atWorld ADS.d) :=
    (h.reads_pow 1).congr (p.sees (q := ADS.d ^ (1:ℝ) = ADS.d) (Real.rpow_one _))
  apply abs_pos.mp
  exact (h.pos_pow 1).trans_le (t.le d (((h.takes hx (Reads.rep x)).and h.sample).mono
    fun ⟨b, s⟩ => letI : UIdx := p.world; s.det _ b))

theorem symm (hx : x ∈ p.bay) : (p.shed x).IsSymm :=
  Matrix.ext fun i j =>
    let r := Reads.rep x
    let u := (h.draws x hx).reads r
    (u.entry j i).eq (u.entry i j) (((h.takes hx r).and h.raw).mono fun ⟨b, k⟩ =>
      letI : UIdx := p.world
      (k.metric _ b).isSymm.apply i j)

theorem periodic (hx : x ∈ p.bay) {δ} (g : p.Time δ) :
    p.shed (shiftT δ x) = p.shed x := by
  by_cases e : p.dw = 1
  · exact h.early e x hx δ g
  obtain ⟨z, ⟨i, ri⟩, k⟩ := g
  rcases k with rfl|⟨a, _⟩
  · have r := Reads.rep x
    have t := model_shiftT trivial ((ri.mul h.reads_period).pair r)
    exact ((h.draws _ (bay_shift hx _)).reads t).eq ((h.draws x hx).reads r)
      (((h.takes hx r).and h.sample).mono fun ⟨b, s⟩ =>
        letI : UIdx := p.world; s.same _ b.1 _)
  exact (e a).elim

theorem close (hx : x ∈ p.bay) (j : ℕ) (hj : j ≤ 2) (q) (hq : Cart.size q ≤ 1) :
    Cart.size (iterZ j (p.shed - Screen.schwarz 1) x q) ≤ p.pow (ADS.s 280) := by
  have u := Reads.rep q
  have r := Reads.rep x
  apply (Survey.reads_iter (by karith [h.lower hx]) (h.draws x hx) r u).size.le
    (h.reads_pow (ADS.s 280))
  have l : Cart.size q < 2 := by karith [hq]
  exact (((h.takes hx r).and h.sample).and (u.size.ev_lt (.ofNat 2) l)).mono
    fun ⟨⟨b, s⟩, v⟩ => letI : UIdx := p.world; s.close _ b j hj _ v.le

theorem variation (hx : x ∈ p.bay) (t z : K) :
    Cart.size (p.shed (shiftT t (rot z x)) - rotM z * p.shed x * (rotM z)ᵀ)
      ≤ p.pow (1.9 * ADS.s 800) := by
  have r := Reads.rep x
  have u := Survey.reads_even r (Reads.rep t) (Reads.rep z)
    (h.draws x hx) (h.draws _ (bay_shift (h.bay_rot hx z) t))
  exact u.size.le (h.reads_pow _) (((h.takes hx r).and h.sample).mono
    fun ⟨b, s⟩ => letI : UIdx := p.world; s.even _ b ..)

theorem equator (d : x ∈ polarDom) (e : x 3 = 0) (hx : polar x ∈ p.bay) (i) (hi : i ≠ 2) :
    |chart polar p.shed x 2 i| ≤ p.pow (1.9 * ADS.s 800) := by
  let y : Hy (V 4) := vec4 (rep (x 0)) (rep (x 1)) (rep (x 2)) 0
  have r : Reads x y := by
    intro j
    fin_cases j
    · exact Reads.rep _
    · exact Reads.rep _
    · exact Reads.rep _
    · change Reads (x 3) _
      rw [e]
      exact .zero
  have m : DrawsAt polar Ax.polar x := DrawsAt.id.castPolar
  have k := ((Paint.drawChart m ⟨_, hol_polar x⟩ (h.draws _ hx)).reads r).entry 2 i
  have b : |x 2| < 6 := by rw [abs_of_pos d.1, ← srad_polar d]; karith [hx.2.2]
  exact k.abs.le (h.reads_pow _) ((((h.takes hx (m.reads r)).and h.sample).and
    ((r.apply 2).abs.ev_lt (.ofNat 6) b)).mono fun ⟨⟨c, s⟩, l⟩ =>
      letI : UIdx := p.world; s.cross _ c rfl l.le i hi)

theorem shed_hol (hx : x ∈ p.bay) : Hol p.shed (disc p.w x) := by
  have m : MapsTo (fun y => (y, 0, 0)) (disc p.w x) (disc p.w x ×ˢ
      (disc p.azimuth (0:K) ×ˢ disc p.delay (0:K))) := fun _ hy => ⟨hy, mem_disc_self, mem_disc_self⟩
  simpa only [zero_div, rot_zero, shiftT_zero] using (h.motion x hx).comp
    (Hol.id.pair (Hol.const _)) m

theorem ricci (hx : x ∈ p.bay) :
    EE.Spot.ricci p.shed x = (-3 * p.m^2) • p.shed x := by
  have d := h.draws x hx
  have r := Reads.rep x
  exact ((d.ricci_coord (h.det hx)).reads r).eq
    (Reads.smul (Reads.mul (Reads.ofNat 3).neg (h.reads_m.pow 2)) (d.reads r))
    (((h.takes hx r).and h.raw).mono fun ⟨b, g⟩ => letI : UIdx := p.world; g.ricci _ b)

theorem safe : p.Safe where
  slow_mem := h.slow_mem
  height_model := h.model
  height_tame := h.tame
  height_hol := h.hol
  height_size := h.height_mem
  model := fun _ hx _ r => (h.draws _ hx).reads r
  tame := fun _ hx _ r => let ⟨_, ⟨_, m⟩, _, t⟩ := h.draws _ hx; t (m mem_disc_self) r
  hol := h.motion
  symm _ := h.symm
  ricci _ := h.ricci
  periodic _ hx _ := h.periodic hx
  close _ := h.close
  variation _ hx _ := h.variation hx
  equator _ d e _ x := h.equator d e x

end ReadyShed
end Port

/-- Persistence of shelter data. -/
theorem Shed.Commission.persistent [Morn] [Gear] [Shed] [Bell] [AlmanacTables]
    [Morn.Ready] [Wave.Seat] [Tuned] (h : Shed.Commission) :
    Persists (fun p => p.ReadyShed) :=
  ⟨h.toReadyShed,
    (((((Later.future.and persists_sound.later).and (Later.ev h.raw)).and
      (Later.ev h.finish)).and (Later.ev h.sample)).and h.cargo.later_light).mono
      fun _ ⟨⟨⟨⟨⟨w, s⟩, r⟩, f⟩, k⟩, l⟩ => Port.sound_ready s w.dw f r k l⟩

variable [Morn] [Gear] [Shed] [Bell] [AlmanacTables] [Shed.Commission]

theorem start : Shed.Start :=
  let h := ‹Shed.Commission›
  ⟨h.raw, h.safe, h.lit, h.far⟩

theorem mature [Morn.Ready] [Wave.Seat] [Tuned] : Shed.Mature :=
  ⟨‹Shed.Commission›.persistent.mono (fun _ h => h.safe)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Harbor.Hold.commission
  SmoothBranching.ADS.Ext.Harbor.start
  SmoothBranching.ADS.Ext.Harbor.mature

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
