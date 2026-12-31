module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Kino
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt.BeltMeridian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Disk pencil coordinates

The belt map and normalized frame for a seat. The map goes from
the coordinates in which the pencil is shot to Cartesian
spacetime; here we track in particular its Jacobian and
regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Seat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Glide Stage Silo Bow
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Request] [Design] [Zoom] (d : Seat)

lemma ortho : d.rotᵀ * d.rot = 1 := by
  rw [rot, diag2_transpose, Matrix.transpose_one, diag2_mul, one_mul, d.axis.transpose_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma ortho' : d.rot * d.rotᵀ = 1 :=
  mul_eq_one_comm.mp d.ortho

lemma rotTop (U : Space K) : top2 (d.rot *ᵥ U) = top2 U := by
  rw [rot, diag2_mulVec, top2_stack2, Matrix.one_mulVec]

lemma rotT (U : Space K) : (d.rot *ᵥ U) 0 = U 0 := congrFun (d.rotTop U) 0
lemma rotZ (U : Space K) : (d.rot *ᵥ U) 1 = U 1 := congrFun (d.rotTop U) 1

lemma rotBot (U : Space K) : bot2 (d.rot *ᵥ U) = d.mer U := by
  rw [rot, diag2_mulVec, bot2_stack2, mer]

lemma mer_dot (U : Space K) : d.mer U ⬝ᵥ d.mer U = U 2 ^ 2 + U 3 ^ 2 := by
  rw [mer, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, d.axis.transpose_mul, Matrix.one_mulVec,
    dotProduct, Fin.sum_univ_two, pow_two, pow_two]
  rfl

lemma mer_length (U : Space K) : (d.mer U ⬝ᵥ d.mer U).sqrt = Bow.mer U := by rw [mer_dot]; rfl

lemma mer_rot (U : Space K) : Bow.mer (d.rot *ᵥ U) = Bow.mer U := by
  rw [← d.mer_length U, ← d.rotBot, dotProduct, Fin.sum_univ_two, Bow.mer, pow_two, pow_two]
  rfl

lemma size_mer [GenericAPI.SizeTheory] (U : Space K) : size (d.mer U) ≤ Bow.mer U := by
  rw [← d.mer_length]
  have h (i) : |d.mer U i| ≤ (d.mer U ⬝ᵥ d.mer U).sqrt := by
    refine le_of_sq_le_sq ?_ (K.sqrt_nonneg _)
    have dn : 0 ≤ d.mer U ⬝ᵥ d.mer U :=
      Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    rw [K.sq_sqrt dn, sq_abs, pow_two]
    exact Finset.single_le_sum (f:= fun j => d.mer U j * d.mer U j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact Belt.size2 (h _) (h _)

lemma axis_limited : Limited d.axis.mat := by
  rw [axis, Net.Axis.k_mat,limited_matrix_iff]
  intro i j
  exact Limited.real _

lemma rot_limited : Limited d.rot := by
  have e := limited_matrix_iff.mp d.axis_limited
  rw [rot, limited_matrix_iff]
  intro i j
  fin_cases i <;> fin_cases j
    <;> first | exact Limited.zero | exact Limited.one |
      exact e 0 0 | exact e 0 1 | exact e 1 0

lemma rot_det : ExactPrice 0 d.rot.det := by
  have e : d.rot.det^2 = 1 := by
    simpa [sq] using congrArg Matrix.det d.ortho
  rcases sq_eq_one_iff.mp e with h | h
  · rw [h]; exact .one
  · rw [h]; exact ExactPrice.one.neg

variable [Block] [Ridge] [Loop]

lemma map_rot (U) : d.belt.chart (d.rot *ᵥ U) = d.map U := by
  rw [Belt.chart, rotT, rotZ, rotBot]
  rfl

lemma metric_eq (g) (U) : d.metric g U =
    d.rotᵀ * d.belt.pull g (d.time U) (d.az U) (d.mer U) * d.rot := by
  simp [metric, map, frame, Belt.pull, Matrix.mul_assoc]

/-- Time-longitude-meridian coordinates. -/
def card (U : Space K) : Space K :=
  stack2 (vec2 (d.time U) (d.az U)) (d.mer U)

omit [Ridge] in
lemma card_bot (U) : bot2 (d.card U) = d.mer U := bot2_stack2 ..

lemma card_send (U) : d.belt.send4 (d.card U) = d.map U := by
  rw [Belt.send4, card_bot]; rfl

lemma card_frame (U) : d.belt.frame4 (d.card U) * d.rot = d.frame U := by
  rw [Belt.frame4, card_bot]; rfl

omit [Ridge] in
section

def stretch : Square K :=
  Matrix.diagonal (vec4 (d.belt.len * K.real (√3)) (d.belt.len / 3) 1 1)

lemma card_eq (U) : d.card U = d.stretch *ᵥ (d.rot *ᵥ U) := by
  have e := d.rotBot U
  funext i
  rw [stretch, Matrix.mulVec_diagonal]
  fin_cases i
  · change d.time U = _ * (d.rot *ᵥ U) 0
    rw [rotT]
    rfl
  · change d.az U = _ * (d.rot *ᵥ U) 1
    rw [rotZ]
    rfl
  · exact (congrFun e 0).symm.trans (one_mul _).symm
  · exact (congrFun e 1).symm.trans (one_mul _).symm

lemma card_lifts : Lifts d.card := by
  rw [funext d.card_eq]
  exact .mulVec (.const _) (.mulVec (.const _) .id)

lemma card_hol (s) : Hol d.card s := by
  rw [funext d.card_eq]
  exact .mulVecZ (.const _) (.mulVecZ (.const _) .id)

lemma card_deriv (U V) : HasDifZ d.card U V (d.card V) := by
  rw [funext d.card_eq]
  simpa only [Matrix.zero_mulVec,zero_add] using
    (HasDifZ.const d.stretch).mulVecZ
      ((HasDifZ.const d.rot).mulVecZ (HasDifZ.id (x := U) (v := V)))

end

variable {d} {w : ℝ} (s : d.belt.Regular w)

include s

lemma stretch_price : Price 0 d.stretch := by
  rw [stretch, price_matrix_iff]
  have p := s.len_price.price.mono s.w_nonneg
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · fin_cases i
    · change Price 0 (d.belt.len * K.real (√3))
      simpa only [add_zero] using p.mul (.real (√3))
    · change Price 0 (d.belt.len / 3)
      rw [div_eq_mul_inv,← map_ofNat K.real, ← map_inv₀]
      simpa only [add_zero] using p.mul (.real (3⁻¹))
    · exact .one
    · exact .one
  · exact .zero

lemma card_price {p U} (h : Price p U) : Price p (d.card U) := by
  rw [d.card_eq]
  simpa only [zero_add] using (stretch_price s).mulVec (d.rot_limited.price.mulVec h)

lemma card_disc (p U) : Set.MapsTo d.card (disc p U) (disc p (d.card U)) := by
  rintro V ⟨q,g,h⟩
  refine ⟨q,g,?_⟩
  simpa only [card_eq, Matrix.mulVec_sub] using card_price s h

lemma jac_stretch (t z p) :
    d.belt.jac t z p * d.stretch = d.belt.len • d.belt.frame t z p := by
  ext i j
  rw [stretch, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  fin_cases j
  · change d.belt.jac _ _ _ i 0 * (d.belt.len * K.real (√3)) =
      d.belt.len * d.belt.frame _ _ _ i 0
    rw [s.jac_zero, s.frame_zero]; ring
  · change d.belt.jac _ _ _ i 1 * (d.belt.len / 3) = d.belt.len * d.belt.frame _ _ _ i 1
    rw [s.jac_one, s.frame_one]; ring
  · exact (mul_one (d.belt.jac _ _ _ i 2)).trans (s.jac_mer _ _ _ _ _ (by decide))
  · exact (mul_one (d.belt.jac _ _ _ i 3)).trans (s.jac_mer _ _ _ _ _ (by decide))

section

variable [GenericAPI.SizeTheory]

omit s [Ridge] in
lemma card_patch (d : Seat) : Set.MapsTo d.card {U | Bow.mer U ≤ 20} Belt.patch := by
  intro U h
  show size (bot2 (d.card U)) ≤ 20
  rw [card_bot]; exact (d.size_mer U).trans h

lemma map_rate : ShiftRate 0 {U | Bow.mer U ≤ 20} d.map := by
  rw [← funext d.card_send]
  exact {
    lifts := s.send_rate.lifts.comp (d.card_lifts.restrict _) d.card_patch
    hol U h := (s.send_rate.hol _ (d.card_patch h)).comp (d.card_hol _) (card_disc s ..)
    diff U h _ k := s.send_rate.diff _ (d.card_patch h) _ (card_disc s _ _ k)
  }

lemma map_deriv [ArcTheory] {U} (h : Bow.mer U ≤ 20) (V) :
    HasDifZ d.map U V (d.belt.len • (d.frame U *ᵥ V)) := by
  have t := d.card_patch h
  have a := (d.card_deriv U V).comp
    (show HolAt d.belt.send4 (d.card U) from ⟨_, s.send_rate.hol _ t⟩)
  rw [(s.send_hasDifZ t _).difZ, d.card_eq V, Matrix.mulVec_mulVec,
    jac_stretch s, Matrix.smul_mulVec, Matrix.mulVec_mulVec] at a
  rw [← funext d.card_send, ← d.card_frame]
  exact a

lemma jac_map [ArcTheory] {U} (h : Bow.mer U ≤ 20) :
    Bow.jac d.map U = d.belt.len • d.frame U := by
  ext i j
  rw [Bow.jac,Matrix.of_apply,Bow.pd,(map_deriv s h _).difZ]
  simp

lemma frame_rate : Rate 0 {U | Bow.mer U ≤ 20} d.frame := by
  rw [← funext d.card_frame]
  exact {
    lifts := (s.frame_rate.lifts.comp (d.card_lifts.restrict _) d.card_patch).mul (.const _)
    hol U h := ((s.frame_rate.hol _ (d.card_patch h)).comp
      (d.card_hol _) (card_disc s ..)).mul (.const _)
    val U h _ k := by
      simpa only [add_zero] using
        (s.frame_rate.val _ (d.card_patch h) _ (card_disc s _ _ k)).mul d.rot_limited.price
  }

lemma frame_det {U} (h : Bow.mer U ≤ 20) : ExactPrice 0 (d.frame U).det := by
  rw [frame, Matrix.det_mul]
  simpa only [add_zero] using (s.frame_det _ _ ((d.size_mer U).trans h)).mul d.rot_det

lemma find_map {U} (h : Bow.mer U ≤ 20) : d.belt.find (d.map U) = d.mer U :=
  s.find_send _ _ ((d.size_mer U).trans h)

end

omit s

variable (d)

omit [Ridge] in
section

def translate (t z : K) : Space K :=
  Bow.shift (t / (d.belt.len * K.real (√3))) (z / (d.belt.len / 3))

def enter (t z : K) (p : KV 2) : Space K :=
  stack2 (top2 (d.translate t z)) (d.axis.matᵀ *ᵥ p)

lemma mer_translate (U t z) : d.mer (U + d.translate t z) = d.mer U := by
  have h : bot2 (U + d.translate t z) = bot2 U := by
    funext i
    fin_cases i
    · exact add_zero (U 2)
    · exact add_zero (U 3)
  rw [mer,mer,h]

lemma mer_enter (t z p) : d.mer (d.enter t z p) = p := by
  rw [mer, enter, bot2_stack2, Matrix.mulVec_mulVec, d.axis.mul_transpose, Matrix.one_mulVec]

lemma radius_enter (t z p) : Bow.mer (d.enter t z p) = (p ⬝ᵥ p).sqrt := by
  rw [← d.mer_length, mer_enter]

end
variable {d}
include s

lemma time_translate (t z) : d.time (d.translate t z) = t := by
  have h : K.real (√3) ≠ 0 := (map_ne_zero K.real).mpr (by positivity)
  exact mul_div_cancel₀ _ (mul_ne_zero s.len_pos.ne' h)

lemma az_translate (t z) : d.az (d.translate t z) = z :=
  mul_div_cancel₀ _ (div_ne_zero s.len_pos.ne' (by norm_num : (3 : K) ≠ 0))

lemma time_add_translate (U t z) :
    d.time (U + d.translate t z) = d.time U + t := by
  rw [time,time,Pi.add_apply,mul_add]
  exact congrArg _ (time_translate s ..)

lemma az_add_translate (U t z) : d.az (U + d.translate t z) = d.az U + z := by
  rw [az,az,Pi.add_apply,mul_add]
  exact congrArg _ (az_translate s ..)

lemma time_enter (t z p) : d.time (d.enter t z p) = t :=
  time_translate s t z

lemma az_enter (t z p) : d.az (d.enter t z p) = z :=
  az_translate s t z

lemma enter_id (U) : d.enter (d.time U) (d.az U) (d.mer U) = U := by
  rw [enter,mer,Matrix.mulVec_mulVec,d.axis.transpose_mul,Matrix.one_mulVec]
  have h : K.real (√3) ≠ 0 := (map_ne_zero K.real).mpr (by positivity)
  funext i
  fin_cases i
  · exact mul_div_cancel_left₀ (U 0) (mul_ne_zero s.len_pos.ne' h)
  · exact mul_div_cancel_left₀ (U 1) (div_ne_zero s.len_pos.ne' (by norm_num : (3 : K) ≠ 0))
  · rfl
  · rfl

lemma map_enter (t z p) : d.map (d.enter t z p) = d.belt.send t z p := by
  rw [map,mer_enter,time_enter s,az_enter s]

lemma map_translate (U t z) :
    d.map (U + d.translate t z) = AxK.rot z (AxK.shiftT t (d.map U)) := by
  rw [map,map,time_add_translate s,az_add_translate s,mer_translate,s.send_shift]

lemma frame_translate (U t z) :
    d.frame (U + d.translate t z) = AxK.rotM z * d.frame U := by
  rw [frame,frame,time_add_translate s,az_add_translate s,mer_translate,s.frame_shift,
    Matrix.mul_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Seat
