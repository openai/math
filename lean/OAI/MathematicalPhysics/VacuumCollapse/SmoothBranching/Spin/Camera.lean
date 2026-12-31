module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Camera frames

A future observer `T` together with a transverse pair (`Pos`) gives
a conformal tetrad `frame`. It sends a standard direction `pilot`
to the given null direction. Both `frame` and `init` (putting raw
columns into a positive pair) are equivariant.

`repair` is an equivariant correction defined on a neighborhood of
conformal tetrads.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Matrix Bichar
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {G H F A : Mat 4 4} {p q : V 3} {T x y : V 4} {e : Pair} {r : ℝ}
variable {n : ℕ∞ω}

local notation "Time" G:arg T:arg => Cone.time (Cone.ofSlice G) T

lemma size_pos (h : Time G T) : 0 < size G T := Real.sqrt_pos.mpr (neg_pos.mpr h.1)

lemma sq_size (h : Time G T) : size G T ^ 2 = -bil G T T :=
  Real.sq_sqrt (neg_nonneg.mpr h.1.le)

lemma size_conformal (hr : 0 ≤ r) (G T) : size (r ^ 2 • G) T = r * size G T := by
  rw [size, smul_bil, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr, size]

lemma size_smul (hr : 0 ≤ r) (G T) : size G (r • T) = r * size G T := by
  rw [size, bil_smul_smul, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr, size]

lemma size_mulVec (h : pull H A = G) (T) : size H (A *ᵥ T) = size G T := by
  rw [size, ← bil_pull, h, size]

lemma size_map (hr : 0 ≤ r) (h : pull H A = r ^ 2 • G) (T) :
    size H (A *ᵥ T) = r * size G T :=
  (size_mulVec h T).trans (size_conformal hr ..)

lemma waveFrame_of_pull (hs : Sliced G) (ht : Sliced H) (h : pull H A = r ^ 2 • G)
    (hr : 0 < r) (hT : Time G T) (hT' : Time H (A *ᵥ T)) :
    WaveFrame G H A :=
  ⟨hs, ht, ⟨_, pow_pos hr _, h⟩, _, hT, hT'.2⟩

lemma Camera.wave (h : Camera G F) (hs : Sliced G) : WaveFrame (eta 4) G F :=
  .of_eta hs (pow_pos (size_pos h.time) 2) h.pull h.time.2

lemma Camera.map (h : Camera G F) (w : WaveFrame G H A) (hd : 0 < A.det) :
    Camera H (A * F) := by
  obtain ⟨c, hc, he⟩ := w.conformal
  rw [← Real.sq_sqrt hc.le] at he
  refine ⟨(w.time_iff (F.col 0)).mpr h.time, ?_, by rw [det_mul]; exact mul_pos hd h.det⟩
  change _ = size H (A *ᵥ F.col 0) ^ 2 • _
  rw [size_map (Real.sqrt_nonneg _) he, mul_pow, pull_mul, he, smul_pull, h.pull, smul_smul]

lemma time_scale (hr : 0 < r) : Time (r • G) T ↔ Time G T := by
  change (bil _ T T < 0 ∧ _) ↔ _
  rw [smul_bil]
  rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hr, neg_pos]
  rfl

lemma Camera.conformal (h : Camera G F) (hr : 0 < r) : Camera (r ^ 2 • G) F where
  time := (time_scale (pow_pos hr _)).mpr h.time
  pull := by rw [smul_pull, h.pull, smul_smul, size_conformal hr.le, mul_pow]
  det := h.det

lemma Camera.resize (h : Camera G F) (hr : 0 < r) : Camera G (r • F) where
  time := by
    refine ⟨?_, mul_pos hr h.time.2⟩
    change bil G (r • _) (r • _) < 0
    rw [bil_smul_smul]
    exact mul_neg_of_pos_of_neg (pow_pos hr _) h.time.1
  pull := by
    rw [pull_smul, h.pull, smul_smul]
    change _ = size G (r • F.col 0) ^ 2 • _
    rw [size_smul hr.le, mul_pow]
  det := by rw [det_smul]; exact mul_pos (pow_pos hr _) h.det

/-! ## Adjust and assemble -/

lemma cols_smul (r : ℝ) (T x y z) :
    r • cols T x y z = cols (r • T) (r • x) (r • y) (r • z) := by
  ext i j; fin_cases j <;> rfl

lemma mul_cols (A : Mat 4 4) (T x y z) :
    A * cols T x y z = cols (A *ᵥ T) (A *ᵥ x) (A *ᵥ y) (A *ᵥ z) := by
  ext i j; fin_cases j <;> rfl

lemma adjust_conformal (hr : 0 < r) (G p T x) : adjust (r • G) p T x = adjust G p T x := by
  rw [adjust, tang_scale hr, smul_bil, smul_bil, mul_div_mul_left _ _ hr.ne', adjust]

lemma adjust_resize (hr : r ≠ 0) (G p T x) : adjust G p (r • T) x = adjust G p T x := by
  rw [adjust, bil_smul_left, bil_smul_left, mul_div_mul_left _ _ hr, adjust]

lemma adjust_smul (G p T) (r : ℝ) (x) : adjust G p T (r • x) = r • adjust G p T x := by
  rw [adjust, bil_smul_right, mul_div_assoc, mul_smul, adjust, smul_sub]

lemma frame_conformal (hr : 0 < r) (G p T e) :
    frame (r ^ 2 • G) p T (r⁻¹ • e) = frame G p T e := by
  simp only [frame, adjust_conformal (pow_pos hr _), Pi.smul_apply, adjust_smul, smul_smul,
    size_conformal hr.le, mul_comm r (size G T), mul_inv_cancel_right₀ hr.ne']

lemma frame_resize (hr : 0 < r) (G p T e) : frame G p (r • T) e = r • frame G p T e := by
  simp only [frame, adjust_resize hr.ne', adjust_smul, size_smul hr.le,
    cols_smul, smul_neg, smul_smul]

lemma frame_rescale (hr : 0 < r) (G p T e) : frame G (r • p) T e = frame G p T e := by
  simp only [frame, adjust, tang_smul _ _ hr]

section
variable (G p T e)

lemma frame_zero : (frame G p T e).col 0 = T := rfl

lemma frame_one : (frame G p T e).col 1 = size G T • adjust G p T (e 0) := rfl

lemma frame_two : (frame G p T e).col 2 = -(size G T • adjust G p T (e 1)) := rfl

lemma frame_three : (frame G p T e).col 3 = -adjust G p T T := rfl

end

lemma proj_adjust (G p T x) : proj G p (adjust G p T x) = proj G p x := by
  rw [adjust, proj_sub, proj_smul, proj_tang, smul_zero, sub_zero]

lemma adjust_proj (ht : bil G T (tang G p) ≠ 0) (x) :
    adjust G p T (proj G p x) = adjust G p T x := by
  rw [adjust, proj, bil_sub_right, bil_smul_right, sub_div, mul_div_cancel_right₀ _ ht,
      sub_smul, sub_sub_sub_cancel_right, adjust]

namespace Beam
variable (h : Beam G p)
include h

lemma adjust_tang (T x) : bil G (tang G p) (adjust G p T x) = bil G (tang G p) x := by
  rw [adjust, bil_sub_right, bil_smul_right, h.null, mul_zero, sub_zero]

lemma bil_adjust (hx : Trans p x) (hy : Trans p y) (T) :
    bil G (adjust G p T x) (adjust G p T y) = bil G x y := by
  have a := (h.adjust_tang T x).trans (h.bil_zero hx)
  have b := (h.adjust_tang T y).trans (h.bil_zero hy)
  rw [← h.bil_proj a b, proj_adjust, proj_adjust, hx.proj, hy.proj]

lemma freq (ht : Time G T) : bil G T (tang G p) < 0 :=
  h.sliced.good.bil_time_causal ht (tang_causal h.sliced h.ne)
    (fun e => one_ne_zero (congrFun e 0))

variable (ht : Time G T)
include ht

lemma freq' : bil G (tang G p) T < 0 := by rw [bil_comm h.sliced.isSymm]; exact h.freq ht

lemma wav_pos : 0 < wav G p ⬝ᵥ T := by
  rw [h.wav_eval]
  exact mul_pos_of_neg_of_neg h.aff_neg (h.freq' ht)

lemma adjust_perp (x) : bil G T (adjust G p T x) = 0 := by
  rw [adjust, bil_sub_right, bil_smul_right, div_mul_cancel₀ _ (h.freq ht).ne, sub_self]

lemma adjust_cross (hx : Trans p x) :
    bil G (adjust G p T T) (adjust G p T x) = 0 := by
  rw [adjust, bil_sub_left, h.adjust_perp ht, bil_smul_left, h.adjust_tang, h.bil_zero hx,
      mul_zero, sub_self]

lemma adjust_sq : bil G (adjust G p T T) (adjust G p T T) = size G T ^ 2 := by
  let a := adjust G p T T
  change bil G _ a = _
  rw [adjust, bil_sub_left, h.adjust_perp ht, bil_smul_left, h.adjust_tang,
      bil_comm h.sliced.isSymm (tang G p), div_mul_cancel₀ _ (h.freq ht).ne, sq_size ht, zero_sub]

lemma frame_pull (he : Screen G p e) : pull G (frame G p T e) = size G T ^ 2 • eta 4 := by
  have cross (i) : bil G (adjust G p T (e i)) (adjust G p T T) = 0 :=
    (bil_comm h.sliced.isSymm ..).trans (h.adjust_cross ht (he.trans i))
  have perp (x) : bil G (adjust G p T x) T = 0 :=
    (bil_comm h.sliced.isSymm ..).trans (h.adjust_perp ht _)
  ext i j
  rw [pull_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [frame_zero, frame_one, frame_two, frame_three, bil_neg_left, bil_neg_right,
      bil_smul_left, bil_smul_right, eta_apply, h.adjust_perp ht, perp,
      h.adjust_sq ht, h.adjust_cross ht (he.trans _), cross,
      h.bil_adjust (he.trans _) (he.trans _), he.gram]

  · rw [sq_size ht, neg_neg]
  · rw [sq]
  · rw [sq]

end Beam

/-! ## Standard camera -/

lemma pilot_two : pilot 2 ≠ 0 := by simp [pilot]

lemma pilot_ne : pilot ≠ 0 := ne_zero_of_patch pilot_two

lemma pilot_beam : Beam (eta 4) pilot := ⟨sliced_eta _, pilot_ne⟩

local notation "u" i:arg => (Pi.single i (1 : ℝ) : V 4)

lemma rad_pilot : rad pilot = 1 := by
  apply (sq_eq_sq₀ (rad_nonneg _) zero_le_one).mp
  simp [rad_sq, pilot, dotProduct, Fin.sum_univ_succ]

lemma wav_pilot : wav (eta 4) pilot = u 0 - u 3 := by
  rw [WaveFrame.wav_eta, rad_pilot]
  funext i; fin_cases i <;> simp [tx, pilot]

lemma tang_pilot : tang (eta 4) pilot = u 0 + u 3 := by
  have P := raise_wav (sliced_eta _) pilot_ne
  rw [aff, inv_eta, wav_pilot, eta_mulVec_apply] at P
  simp at P
  rw [← neg_neg (tang _ pilot), ← P]
  funext i
  rw [Pi.neg_apply, eta_mulVec_apply]
  fin_cases i <;> simp

/-- A standard positive pair uses minus the second spatial axis. -/
def pilotPair : Pair := ![u 1, -u 2]

private lemma eta_single (i j) : bil (eta 4) (u i) (u j) = eta 4 i j := by
  rw [bil, mulVec_single_one, single_dotProduct, one_mul]; rfl

lemma gs_eq (h₁ : bil G x x = 1) (h₂ : bil G y y = 1) (h : bil G y x = 0) :
    gs G x y = ![x, y] := by
  simp [gs, normal, h₁, h₂, h]

lemma std_pilot : std 2 (eta 4) pilot = pilotPair := by
  have e : axis 2 (2+1) pilot = u 1 := by
    change axis 2 0 _ = _
    funext i; fin_cases i <;> simp [axis, pilot, tx] <;> rfl
  have f : pilot 2 • axis 2 (2+2) pilot = -u 2 := by
    change (-1 : ℝ) • axis 2 1 _ = _
    funext i; fin_cases i <;> simp [axis, pilot, tx] <;> rfl
  rw [std, e, f, pilotPair]
  apply gs_eq <;> simp [bil_neg_right, bil_neg_left, eta_single, eta_apply]

lemma pilotPair_pos : Pos (eta 4) pilot pilotPair :=
  std_pilot ▸ std_pos (sliced_eta _) pilot_two

lemma frame_pilot : frame (eta 4) pilot (u 0) pilotPair = 1 := by
  simp [frame, pilotPair, size, adjust, tang_pilot, eta_single, bil_neg_right, bil_add_right,
    eta_apply]
  ext i j
  fin_cases j <;> simp [cols, Matrix.one_apply, Pi.single_apply]

lemma frame_lift (G p T e) :
    frame G p T e *ᵥ tang (eta 4) pilot =
      (bil G T T / bil G T (tang G p)) • tang G p := by
  rw [tang_pilot, mulVec_add, mulVec_single_one, mulVec_single_one,
      frame_zero, frame_three, adjust, ← sub_eq_add_neg, sub_sub_cancel]

namespace Beam

lemma frame_link (h : Beam G p) (ht : Time G T) (he : Screen G p e) :
    Link (eta 4) pilot G p ((size G T)⁻¹ • frame G p T e) := by
  refine Link.of_lift pilot_beam h (c := (size G T)⁻¹ * (bil G T T / bil G T (tang G p)))
    ?_ ?_
  · rw [pull_smul, h.frame_pull ht he, inv_pow, inv_smul_smul₀ (pow_pos (size_pos ht) _).ne']
  · rw [smul_mulVec, frame_lift, smul_smul]

end Beam

lemma Screen.sent_pilot (he : Screen G p e) (ht : Time G T) :
    sent G p ((size G T)⁻¹ • frame G p T e) pilotPair = e := by
  funext i
  rw [sent, send, smul_mulVec]
  fin_cases i
  · rw [show pilotPair _ = u 1 from rfl, mulVec_single_one, frame_one,
        inv_smul_smul₀ (size_pos ht).ne', proj_adjust, (he.trans _).proj]
    rfl
  · rw [show pilotPair _ = -u 2 from rfl, mulVec_neg, mulVec_single_one, frame_two, neg_neg,
        inv_smul_smul₀ (size_pos ht).ne', proj_adjust, (he.trans _).proj]
    rfl

lemma Pos.camera (he : Pos G p e) (hs : Sliced G) (ht : Time G T) :
    Camera G (frame G p T e) := by
  have h : Beam G p := ⟨hs, he.ne⟩
  refine ⟨ht, h.frame_pull ht he.toScreen, ?_⟩
  have d := ((h.frame_link ht he.toScreen).pos_iff pilotPair_pos).mp
    ((he.sent_pilot ht).symm ▸ he)
  rwa [det_smul, mul_pos_iff_of_pos_left (pow_pos (inv_pos.mpr (size_pos ht)) _)] at d

lemma Beam.frame_wav (h : Beam G p) (he : Screen G p e) (T) :
    (frame G p T e)ᵀ *ᵥ wav G p = (wav G p ⬝ᵥ T) • wav (eta 4) pilot := by
  rw [wav_pilot]
  funext i
  change (frame G p T e).col i ⬝ᵥ _ = _
  rw [dotProduct_comm, h.wav_eval, h.wav_eval]
  fin_cases i <;> simp [frame_zero, frame_one, frame_two, frame_three, bil_neg_right,
    bil_smul_right, h.adjust_tang, h.bil_zero (he.trans _)]

/-! ## Initialize -/

lemma Trans.seat (hx : Trans p x) (hs : Sliced G) (hn : p ≠ 0) (T) :
    seat G p T x = x := by
  rw [Spin.seat, (Beam.bil_zero ⟨hs, hn⟩ hx), zero_div, zero_smul, sub_zero, hx.proj]

lemma seat_conformal (hr : 0 < r) (G p T x) : seat (r • G) p T x = seat G p T x := by
  rw [seat, tang_scale hr, smul_bil, smul_bil, mul_div_mul_left _ _ hr.ne', proj, tang_scale hr]
  rfl

lemma init_conformal (hr : 0 < r) (G p T x y) :
    init (r ^ 2 • G) p T x y = r⁻¹ • init G p T x y := by
  simp only [init, seat_conformal (pow_pos hr _), gs_conformal hr]

lemma initOK_conformal (hr : 0 < r) :
    InitOK (r • G) p T x y ↔ InitOK G p T x y := by
  simp only [InitOK, seat_conformal hr]

lemma seat_rescale (hr : 0 < r) (G p T x) : seat G (r • p) T x = seat G p T x := by
  simp only [seat, proj, tang_smul _ _ hr]

lemma init_rescale (hr : 0 < r) (G p T x y) : init G (r • p) T x y = init G p T x y := by
  simp only [init, seat_rescale hr]

lemma initOK_rescale (hr : 0 < r) : InitOK G (r • p) T x y ↔ InitOK G p T x y := by
  simp only [InitOK, seat_rescale hr, vol_rescale, mul_pos_iff_of_pos_left hr]

lemma seat_resize (hr : r ≠ 0) (G p T x) :
    seat G p (r • T) (r • x) = r • seat G p T x := by
  rw [seat, bil_smul_right, bil_smul_right, mul_div_mul_left _ _ hr, smul_comm _ r T,
      ← smul_sub, proj_smul, seat]

lemma init_resize (hr : 0 < r) (G p T x y) :
    init G p (r • T) (r • x) (r • y) = init G p T x y := by
  rw [init, seat_resize hr.ne', seat_resize hr.ne', gs_smul hr, gs, normal_smul hr]
  rfl

lemma initOK_resize (hr : 0 < r) : InitOK G p (r • T) (r • x) (r • y) ↔ InitOK G p T x y := by
  simp only [InitOK, seat_resize hr.ne', vol_smul_left, vol_smul_right,
    mul_pos_iff_of_pos_left hr]

lemma InitOK.ne (h : InitOK G p T x y) : p ≠ 0 := by
  rintro rfl
  simp [InitOK, vol_eq] at h

lemma Beam.trans_seat (h : Beam G p) (ht : Time G T) (x) :
    Trans p (seat G p T x) := by
  rw [seat, h.trans_proj_iff, bil_sub_right, bil_smul_right,
      div_mul_cancel₀ _ (h.freq' ht).ne, sub_self]

lemma InitOK.pos (h : InitOK G p T x y) (hs : Sliced G) (ht : Time G T) :
    Pos G p (init G p T x y) :=
  gs_pos hs (Beam.trans_seat ⟨hs, h.ne⟩ ht _) (Beam.trans_seat ⟨hs, h.ne⟩ ht _) h

lemma Pos.initOK (he : Pos G p e) (hs : Sliced G) (T) : InitOK G p T (e 0) (e 1) := by
  rw [InitOK, (he.trans 0).seat hs he.ne, (he.trans 1).seat hs he.ne]
  exact he.pos

lemma Pos.init_eq (he : Pos G p e) (hs : Sliced G) (T) : init G p T (e 0) (e 1) = e := by
  rw [init, (he.trans 0).seat hs he.ne, (he.trans 1).seat hs he.ne,
      gs_eq (he.gram 0 0) (he.gram 1 1) (he.gram 1 0)]
  funext i; fin_cases i <;> rfl

/-! ## Covariance -/

namespace Link
variable (h : Link G p H q A)
include h

lemma send_normal (hx : Trans p x) :
    send H q A (normal G x) = normal H (send H q A x) := by
  rw [normal, normal, h.bil_send hx hx, send_smul]

lemma send_rest (hx : Trans p x) (hy : Trans p y) :
    send H q A (rest G x y) = rest H (send H q A x) (send H q A y) := by
  rw [rest, send_sub, send_smul, rest, ← h.send_normal hx, h.bil_send hy (hx.normal G)]

lemma sent_gs (hx : Trans p x) (hy : Trans p y) :
    sent H q A (gs G x y) = gs H (send H q A x) (send H q A y) := by
  funext i; fin_cases i
  · exact h.send_normal hx
  · exact (h.send_normal (hx.rest hy G)).trans (congrArg _ (h.send_rest hx hy))

lemma send_seat (T x) : send H q A (seat G p T x) = seat H q (A *ᵥ T) (A *ᵥ x) := by
  rw [seat, h.send_proj, send, mulVec_sub, mulVec_smul, ← h.scale_bil, ← h.scale_bil,
      mul_div_mul_left _ _ h.scale_ne, seat]

lemma sent_init (ht : Time G T) (x y) :
    sent H q A (init G p T x y) = init H q (A *ᵥ T) (A *ᵥ x) (A *ᵥ y) := by
  rw [init, h.sent_gs (h.src.trans_seat ht _) (h.src.trans_seat ht _),
      h.send_seat, h.send_seat, init]

lemma initOK (ht : Time G T) (hd : 0 < A.det) :
    InitOK H q (A *ᵥ T) (A *ᵥ x) (A *ᵥ y) ↔ InitOK G p T x y := by
  rw [InitOK, ← h.send_seat, ← h.send_seat,
      h.orientation (h.src.trans_seat ht _) (h.src.trans_seat ht _),
      mul_pos_iff_of_pos_left hd, InitOK]

lemma scale_bil' (T) :
    scale A G p * bil H (A *ᵥ T) (tang H q) = bil G T (tang G p) := by
  rw [← bil_smul_right, ← h.lift_eq, h.bil_mulVec]

lemma mulVec_adjust (T x) :
    A *ᵥ adjust G p T x = adjust H q (A *ᵥ T) (A *ᵥ x) := by
  rw [adjust, mulVec_sub, mulVec_smul, h.lift_eq, smul_smul, ← h.scale_bil', div_mul_eq_mul_div,
      mul_comm _ (scale A G p), mul_div_mul_left _ _ h.scale_ne, adjust, h.bil_mulVec]

lemma mul_frame (ht : Time G T) (e) :
    A * frame G p T e = frame H q (A *ᵥ T) (sent H q A e) := by
  have hf : bil H (A *ᵥ T) (tang H q) ≠ 0 := right_ne_zero_of_mul
    ((h.scale_bil' T).symm ▸ (h.src.freq ht).ne)
  simp only [frame, mul_cols, mulVec_smul, mulVec_neg, h.mulVec_adjust,
    sent, send, adjust_proj hf, size_mulVec h.pull]

end Link

/-! ## Repair -/

lemma repair_col (G F) : (repair G F).col 0 = F.col 0 :=
  mulVec_single_one F 0

lemma repair_map (hr : 0 < r) (he : pull H A = r ^ 2 • G) (F) :
    repair H (A * F) = A * repair G F := by
  simp only [repair, pull_mul, he, smul_pull, std_conformal hr, frame_conformal hr, mul_assoc]

lemma repair_conformal (hr : 0 < r) (G F) : repair (r ^ 2 • G) F = repair G F := by
  simpa using repair_map hr (pull_one (r ^ 2 • G)) F

lemma repair_resize (hr : 0 < r) (G F) : repair G (r • F) = r • repair G F := by
  simp only [repair, pull_smul, std_conformal hr, frame_conformal hr, smul_mul_assoc]

lemma Camera.repairOK (h : Camera G F) : RepairOK G F :=
  ⟨by rw [h.pull]; exact (sliced_eta _).smul (pow_pos (size_pos h.time) _), h.time, h.det⟩

lemma Camera.repair_eq (h : Camera G F) : repair G F = F := by
  simp only [repair, h.pull, std_conformal (size_pos h.time), frame_conformal (size_pos h.time),
    std_pilot, frame_pilot, mul_one]

namespace RepairOK

variable (h : RepairOK G F)
include h

lemma map (w : WaveFrame G H A) (hd : 0 < A.det) : RepairOK H (A * F) where
  sliced := by
    obtain ⟨c, hc, he⟩ := w.conformal
    rw [pull_mul, he, smul_pull]
    exact h.sliced.smul hc
  time := (w.time_iff (F.col 0)).mpr h.time
  det := by rw [det_mul]; exact mul_pos hd h.det

lemma conformal (hr : 0 < r) : RepairOK (r • G) F :=
  ⟨by rw [smul_pull]; exact h.sliced.smul hr, (time_scale hr).mpr h.time, h.det⟩

lemma resize (hr : 0 < r) : RepairOK G (r • F) where
  sliced := by rw [pull_smul]; exact h.sliced.smul (pow_pos hr _)
  time := by
    refine ⟨?_, mul_pos hr h.time.2⟩
    change bil G (r • _) (r • _) < 0
    rw [bil_smul_smul]
    exact mul_neg_of_pos_of_neg (pow_pos hr _) h.time.1
  det := by rw [det_smul]; exact mul_pos (pow_pos hr _) h.det

lemma time_pull : Time (pull G F) (u 0) := by
  refine ⟨?_, by simp⟩
  rw [bil_pull, mulVec_single_one]
  exact h.time.1

lemma camera : Camera G (repair G F) := by
  have c := (std_pos h.sliced pilot_two).camera h.sliced h.time_pull
  refine ⟨by rw [repair_col]; exact h.time, ?_, ?_⟩
  · have e := size_mulVec (show pull G F = _ from rfl) (u 0)
    rw [mulVec_single_one] at e
    rw [repair_col, e]
    simp only [repair, pull_mul, c.pull, frame_zero]
  · simp only [repair, det_mul]
    exact mul_pos h.det c.det

end RepairOK

/-! ## Regularity and openness -/

lemma cd_size (ht : Time G T) :
    ContDiffAt ℝ n (fun a => size a.1 a.2) (G, T) :=
  (contDiffAt_fst.bil contDiffAt_snd contDiffAt_snd).neg.sqrt (neg_pos.mpr ht.1).ne'

lemma cd_cols : ContDiff ℝ n (fun a : V 4 × V 4 × V 4 × V 4 =>
    cols a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  refine (contDiff_pi.mpr fun i => ?_).matrix_transpose
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd.fst
  · exact contDiff_snd.snd.snd

namespace Beam

variable (h : Beam G p) (ht : Time G T)
include h ht

lemma cd_adjust (x) :
    ContDiffAt ℝ n (fun a => adjust a.1 a.2.1 a.2.2.1 a.2.2.2) (G, p, T, x) := by
  have c := (h.cd_tang (m := n)).comp (G, p, T, x) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact contDiffAt_snd.snd.snd.sub
    (((contDiffAt_fst.bil contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd).div
      (contDiffAt_fst.bil contDiffAt_snd.snd.fst c) (h.freq ht).ne).smul c)

lemma cd_frame (e) :
    ContDiffAt ℝ n (fun a => frame a.1 a.2.1 a.2.2.1 a.2.2.2) (G, p, T, e) := by
  have cs := (cd_size (n := n) ht).comp (G, p, T, e)
    (contDiffAt_fst.prodMk contDiffAt_snd.snd.fst)
  have c (i : Fin 2) := cs.smul ((h.cd_adjust ht (e i)).comp (G, p, T, e)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk
      (contDiffAt_pi.mp contDiffAt_snd.snd.snd i)))))
  have d := (h.cd_adjust (n := n) ht T).comp (G, p, T, e)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
      (contDiffAt_snd.snd.fst.prodMk contDiffAt_snd.snd.fst)))
  exact cd_cols.contDiffAt.comp _ (contDiffAt_snd.snd.fst.prodMk
    ((c 0).prodMk ((c 1).neg.prodMk d.neg)))

lemma cd_seat (x) :
    ContDiffAt ℝ n (fun a => seat a.1 a.2.1 a.2.2.1 a.2.2.2) (G, p, T, x) := by
  have c := (h.cd_tang (m := n)).comp (G, p, T, x) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact (h.cd_proj _).comp (G, p, T, x) (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (contDiffAt_snd.snd.snd.sub (((contDiffAt_fst.bil c contDiffAt_snd.snd.snd).div
      (contDiffAt_fst.bil c contDiffAt_snd.snd.fst) (h.freq' ht).ne).smul contDiffAt_snd.snd.fst))))

private lemma cd_seats (x y) : ContDiffAt ℝ n
    (fun a => (seat a.1 a.2.1 a.2.2.1 a.2.2.2.1, seat a.1 a.2.1 a.2.2.1 a.2.2.2.2))
    (G, p, T, x, y) :=
  ((h.cd_seat ht x).comp (G, p, T, x, y) (contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk contDiffAt_snd.snd.snd.fst)))).prodMk
  ((h.cd_seat ht y).comp (G, p, T, x, y) (contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.fst.prodMk contDiffAt_snd.snd.snd.snd))))

end Beam

lemma InitOK.cd (h : InitOK G p T x y) (hs : Sliced G) (ht : Time G T) :
    ContDiffAt ℝ n (fun a => init a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) (G, p, T, x, y) := by
  have b : Beam G p := ⟨hs, h.ne⟩
  obtain ⟨u', v⟩ := gs_sizes hs (b.trans_seat ht x) (b.trans_seat ht y) (ne_of_gt h)
  exact (contDiffAt_gs u' v).comp (G, p, T, x, y) (contDiffAt_fst.prodMk (b.cd_seats ht _ _))

lemma InitOK.eventually (h : InitOK G p T x y) (hs : Sliced G) (ht : Time G T) :
    ∀ᶠ a in 𝓝 (G, p, T, x, y), InitOK a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 :=
  ((contDiff_vol (m := 0)).contDiffAt.comp _ (contDiffAt_snd.fst.prodMk
    (Beam.cd_seats ⟨hs, h.ne⟩ ht x y))).continuousAt.eventually (lt_mem_nhds h)

lemma RepairOK.cd (h : RepairOK G F) :
    ContDiffAt ℝ n (fun a => repair a.1 a.2) (G, F) := by
  have c : ContDiffAt ℝ n (fun a => pull a.1 a.2) (G, F) :=
    contDiffAt_fst.pull contDiffAt_snd
  have s := (contDiffAt_std h.sliced pilot_two).comp (G, F) (c.prodMk contDiffAt_const)
  have e := (Beam.cd_frame ⟨h.sliced, pilot_ne⟩ h.time_pull _).comp (G, F)
    (c.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk s)))
  exact contDiffAt_snd.matrix_mul e

variable {ι : Type*} {l : Filter ι} {g f : ι → Mat 4 4}

lemma eventually_time (ht : Time G T) (hg : Tendsto g l (𝓝 G))
    {t : ι → V 4} (hv : Tendsto t l (𝓝 T)) : ∀ᶠ i in l, Time (g i) (t i) :=
  ((hg.bil hv hv).eventually (gt_mem_nhds ht.1)).and
    ((tendsto_pi_nhds.mp hv 0).eventually (lt_mem_nhds ht.2))

lemma RepairOK.eventually (h : RepairOK G F) (hg : Tendsto g l (𝓝 G))
    (hf : Tendsto f l (𝓝 F)) (hs : ∀ᶠ i in l, (g i).IsSymm) :
    ∀ᶠ i in l, RepairOK (g i) (f i) := by
  filter_upwards [(hg.pull hf).eventually_sliced h.sliced (hs.mono fun _ hi => hi.pull _),
      eventually_time h.time hg (hf.matrix_col 0), hf.matrix_det.eventually (lt_mem_nhds h.det)]
    with i h1 h2 h3 using ⟨h1, h2, h3⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin
