module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Engaging the fan with its launch socket

We check that the ray engine can start from our data. The motion
it would use as merely a lead at launch is here *exactly* the
correct initial velocity. To justify this, we first prove adequate
transversality via a Gram estimate.

We then engage the round ray model. We pay all launch costs
at the natural seed normalization, and so complete readiness
of the guided rays through short affine times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Dime KArith
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix
open DSL Geod Filter Set ZoomCalc.BigZ
export Geod (vel)
set_option linter.unusedSectionVars false -- uniform contract hypotheses internally

variable [Zoom] [GenericTheory] [ArcTheory] [ElemTheory] [KerrK.Theory]

/-- Matrix of four columns. -/
@[dime_expand] def four (x y z w : V4 K) : Mat4 K :=
  (Matrix.of ![x, y, z, w])ᵀ

lemma shear (x y z w : V4 K) (k : K) :
    (four x (y - k • x) z w).det = (four x y z w).det := by
  rw [← Matrix.det_updateCol_add_smul_self (four x y z w)
    (show (1 : Fin 4) ≠ 0 by decide) (-k), sub_eq_add_neg, ← neg_smul]
  congr 1
  exact Matrix.ext fun _ j => by fin_cases j <;> rfl

lemma border {m : Mat4 K} (r : m 3 = ![-1, 0, 0, 0]) (c : mᵀ 3 = ![-1, 0, 0, 0]) :
    m.det = -(m 2 2 * m 1 1 - m 2 1 * m 1 2) := by
  have c0 : m 0 3 = -1 := congrFun c 0
  have c1 : m 1 3 = 0 := congrFun c 1
  have c2 : m 2 3 = 0 := congrFun c 2
  have e : m.det = (m.submatrix (Fin.succAbove 3) (Fin.succAbove 0)).det := by
    rw [Matrix.det_succ_row m 3, Fin.sum_univ_four, r]
    change (-1) ^ (3 : ℕ) * -1 * _ + _ * 0 * _ + _ * 0 * _ + _ * 0 * _ = _
    norm_num
  rw [e, Matrix.det_succ_column _ 2, Fin.sum_univ_three, Matrix.det_fin_two]
  change (-1) ^ (2 : ℕ) * m 0 3 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) +
    _ * m 1 3 * _ + _ * m 2 3 * _ = _
  rw [c0, c1, c2]
  ring

lemma gram_det {g : Mat4 K} {x y z w}
    (s : g.IsSymm) (t : bil g w x = -1)
    (a : bil g w y = 0) (b : bil g w z = 0) (n : bil g w w = 0) :
    (four x y z w).det ^ 2 * g.det = -(gram g z y).det := by
  let F := four x y z w
  have h : (Fᵀ * (g * F)) 3 = ![-1, 0, 0, 0] := ext4 t a b n
  have k : (Fᵀ * (g * F))ᵀ 3 = ![-1, 0, 0, 0] := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, s.eq, Matrix.mul_assoc]
      using h
  have e := border h k
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_comm _ (F).det, ← mul_assoc,
    ← sq] at e
  rw [Matrix.det_fin_two]
  exact e

attribute [dime_expand] Geod.gram

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K)

def baseGram := gram (g (B.start gloss l)) (meridian B gloss l) (needle B gloss g c l)

def initialFrame := four (E₀ B) (row B gloss l) (meridian B gloss l) (bolt B gloss g c l)

@[dime_expand] def baseGram₀ : Mat2 K := !![9, 0; 0, 3]

lemma baseGram_det₀ : baseGram₀.det = 27 := by norm_num [Matrix.det_fin_two, baseGram₀]

lemma gram_ref :
    gram (refForm B l) ((3 : K) • H₀ B gloss l) (D₀ B gloss l) = baseGram₀ := by
  rw [gram, bil_smul_left, bil_smul_right, bil_smul_left, bil_smul_right,
    ref_H, ref_H, ref_D, ref_D, D_unit, H_unit, DH, dotProduct_comm, DH]
  norm_num [baseGram₀]

end

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma bolt_meridian : bil (g (B.start gloss l)) (bolt B gloss g c l) (meridian B gloss l) = 0 := by
  rw [meridian, bil_smul_right, h.bolt_H hl, mul_zero]

lemma initialFrame_volume :
    (initialFrame B g c l).det ^ 2 * (g (B.start gloss l)).det =
      -(baseGram B g c l).det := by
  rw [initialFrame, ← shear _ _ _ _ (tilt B gloss g c l / B.s)]
  exact gram_det (h.symm hl) (h.bolt_time hl)
    (h.needle_kernel hl) (h.bolt_meridian hl) (h.bolt_null hl)

lemma gram_correct :
    baseGram B g c l = gram (g (B.start gloss l)) (meridian B gloss l) (counter B gloss g c l) := by
  simp only [baseGram, gram, counter, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
    h.bolt_null hl, h.bolt_meridian hl, h.needle_kernel hl, mul_zero, add_zero]
  rw [bil_symm _ _ (bolt B gloss g c l) (h.symm hl), h.bolt_meridian hl, mul_zero, add_zero,
    bil_symm _ _ (bolt B gloss g c l) (h.symm hl), h.needle_kernel hl, mul_zero, add_zero]

lemma gram_err : size (baseGram B g c l - baseGram₀) ≤ f.C ^ 2000 * B.p ^ 2 := by
  rw [h.gram_correct hl, ← gram_ref B l, meridian]
  pay h [h.costs hl, h.counter_err hl]

lemma initial_low : Low 0 (initialFrame B g c l).det := by
  have m : (baseGram B g c l).det ≥ 26 := by
    apply margin (y := 27) _ (by norm_num)
    rw [← baseGram_det₀]
    pay h [h.gram_err hl]
  have d : -2 ≤ (g (B.start gloss l)).det := by
    apply margin (y := -1) _ (by norm_num)
    rw [sub_neg_eq_add]
    pay h [h.det (h.band hl)]
  have lo : 1 ≤ |(initialFrame B g c l).det| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    karith [h.initialFrame_volume hl, mul_le_mul_of_nonneg_left d
      (sq_nonneg (initialFrame B g c l).det), m]
  zprice +sign [lo]

lemma initial_det : (initialFrame B g c l).det ≠ 0 := (h.initial_low hl).ne_zero

end Gate

/-! ### Socket data -/

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K)

def initialJ : Launch K := ![1, tilt B gloss g c l / B.s, 0]

def initialSocket : Socket K :=
  ⟨g (B.start gloss l), initialFrame B g c l, initialJ B g c l⟩

@[dime_expand] def momentum : K4 := -(g (B.start gloss l) *ᵥ bolt B gloss g c l)
def port : Phase K := (B.start gloss l, momentum B g c l)

end

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

omit hl in
lemma regular {x} (hx : x ∈ Round.band) : (g x).det ≠ 0 :=
  ne_of_lt (by karith [(abs_le.mp (h.service.slate x hx).det).2])

lemma raise : (g (B.start gloss l))⁻¹ *ᵥ momentum B g c l = -bolt B gloss g c l := by
  rw [momentum, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (h.regular (h.band hl)).isUnit, Matrix.one_mulVec]

lemma port_vel : vel g (port B g c l) = bolt B gloss g c l := by
  simp only [port, vel, h.raise hl, neg_neg]

lemma pair (y) :
    y ⬝ᵥ momentum B g c l = -bil (g (B.start gloss l)) (bolt B gloss g c l) y := by
  rw [momentum, dotProduct_neg, bil_symm _ _ _ (h.symm hl), bil]

lemma momentum_null : momentum B g c l ⬝ᵥ bolt B gloss g c l = 0 := by
  rw [dotProduct_comm, h.pair hl, h.bolt_null hl, neg_zero]

lemma socket_P : (initialSocket B g c l).P = momentum B g c l := by
  have pull : (initialFrame B g c l)ᵀ *ᵥ momentum B g c l = pack (initialJ B g c l) 0 := by
    apply ext4
    · change E₀ B ⬝ᵥ momentum B g c l = 1
      rw [h.pair hl, h.bolt_time hl, neg_neg]
    · change row B gloss l ⬝ᵥ momentum B g c l = tilt B gloss g c l / B.s
      rw [h.pair hl, tilt, form, neg_mul, neg_div, mul_div_cancel_left₀ _ h.s.ne']
    · change meridian B gloss l ⬝ᵥ momentum B g c l = 0
      rw [h.pair hl, h.bolt_meridian hl, neg_zero]
    · exact (dotProduct_comm ..).trans (h.momentum_null hl)
  simp only [Socket.P, initialSocket]
  rw [← pull, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (h.initial_det hl).isUnit, Matrix.transpose_one, Matrix.one_mulVec]

lemma socket_c : (initialSocket B g c l).c = 0 := by
  rw [Socket.c, h.socket_P hl, bil, initialSocket, h.raise hl, dotProduct_neg,
    h.momentum_null hl, neg_zero]

lemma socket_b : (initialSocket B g c l).b = 1 := by
  have e : (initialFrame B g c l)ᵀ *ᵥ (initialSocket B g c l).n = pack 0 1 := by
    simp only [Socket.n, initialSocket]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ (h.initial_det hl).isUnit, Matrix.transpose_one, Matrix.one_mulVec]
  rw [Socket.b, h.socket_P hl, bil]
  change -(_ ⬝ᵥ (g (B.start gloss l))⁻¹ *ᵥ _) = 1
  rw [h.raise hl, dotProduct_neg, neg_neg, dotProduct_comm]
  exact congrFun e 3

lemma socket_delta : (initialSocket B g c l).delta = 1 := by
  rw [Socket.delta, h.socket_c hl, h.socket_b hl]
  ring

lemma socket_root : (initialSocket B g c l).root = momentum B g c l := by
  rw [Socket.root_def, Socket.rootWith, h.socket_P hl, h.socket_c hl, zero_div, zero_smul,
    add_zero]

omit hl in
lemma fee_ok : 0 ≤ cost w := h.nonneg.trans h.cost_ge

lemma socket_margin : (initialSocket B g c l).Margin (cost w) := by
  refine ⟨(h.initial_low hl).mono h.fee_ok, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h.socket_b hl, h.socket_delta hl]
  all_goals first | exact one_pos | zprice [h.fee_ok]

end Gate

/-! ### Identifying the launch data -/

/-- Label zone with margin around the field; crop exact. -/
structure Cleared (l : Launch K) : Prop where
  one : |l 1| < 0.97
  two : |l 2| < 2.5

namespace Cleared
variable {l : Launch K}

lemma of_field (h : l ∈ field) : Cleared l :=
  ⟨h.1.trans_lt (by norm_num), h.2.trans_lt (by norm_num)⟩

variable (h : Cleared l)
include h

lemma eq : clamp gloss l = l :=
  ext3 rfl (clip_eq (h.one.le.trans (by norm_num))) (clip_eq (h.two.le.trans (by norm_num)))

lemma wide : Wide l :=
  ⟨h.one.trans (by norm_num), h.two.trans (by norm_num)⟩

lemma germ : ∀ᶠ x in nhdsZ l, Cleared x := by
  filter_upwards [Wide.near_lt (HolAt.id.apply 1) h.one, Wide.near_lt (HolAt.id.apply 2) h.two]
    with x h k
  exact ⟨h, k⟩

end Cleared

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Cleared l)
include h hl

local notation "F" => fan B g c
local notation "ℓ" => B.label l

lemma table_data : (F).table l = data B g c l := by rw [h.table, hl.eq]

lemma lead : (F).guide.lead ℓ = bolt B gloss g c l := congrArg Prod.fst (h.table_data hl)

lemma focus_eq : (F).fringe.focus ℓ = focus B g c l :=
  congrArg (fun p => p.2.2) (h.table_data hl)

lemma tilt_eq : (F).fringe.tilt ℓ = tilt B gloss g c l :=
  congrArg (fun p => p.2.1) (h.table_data hl)

lemma key_eq : (F).guide.j ℓ = initialJ B g c l := by
  change ![1, (F).fringe.tilt ℓ / B.s, 0] = _
  rw [h.tilt_eq hl, initialJ]

lemma q : (F).guide.q ℓ = B.start gloss l :=
  congrArg (B.start gloss) (h.normLabel_label l)

lemma q_tip (v : Launch K) :
    Tip ℓ v (F).guide.q
      (v 0 • E₀ B + v 1 • row B gloss l + v 2 • meridian B gloss l) := by
  refine ((Tip.id ℓ v).normLabel B).thenTip (g := B.start gloss) ?_
  rw [h.normLabel_label]
  exact launch_tip B l h.toPositive v

lemma frame_eq : (F).guide.frame ℓ = initialFrame B g c l := by
  simp only [Guide.frame, h.lead hl, (h.q_tip hl _).val]
  have e :
      (fun i => (Pi.single i 1 : Launch K) 0 • E₀ B +
        (Pi.single i 1 : Launch K) 1 • row B gloss l +
        (Pi.single i 1 : Launch K) 2 • meridian B gloss l)
      = ![E₀ B, row B gloss l, meridian B gloss l] :=
    funext fun i => by fin_cases i <;> simp
  rw [e]
  exact Matrix.ext fun _ j => by fin_cases j <;> rfl

lemma target :
    (F).guide.socket ℓ ((F).guide.j ℓ) = initialSocket B g c l := by
  rw [Guide.socket, h.q hl, h.frame_eq hl, h.key_eq hl]
  rfl

lemma start : (F).guide.start ℓ ((F).guide.j ℓ) = port B g c l := by
  rw [Guide.start, h.target hl, h.socket_root hl.wide, h.q hl, port]

lemma ride (t : K) : (F).guide.ride (ℓ, t) = sail g (port B g c l) t := by
  simp only [Guide.ride, Guide.run, h.start hl]
  rfl

lemma ride_zero : (F).guide.ride (ℓ, 0) = port B g c l := by
  rw [h.ride hl, sail_zero]

lemma position_zero : (F).guide.Z (ℓ, 0) = B.start gloss l :=
  congrArg Prod.fst (h.ride_zero hl)

/-! ### Fee estimates -/

lemma q_swirl : Swirl (around (cost w) ℓ) w (F).guide.q := by
  have s := h.norm_swirl ((Swirl.id _ ℓ).mono h.cost_bound)
  obtain ⟨z, j⟩ := hl.wide.price
  rw [← h.normLabel_label l] at z j
  exact ((Held.foot s h.nonneg z j).cart h.toTemper).swirl

lemma q_fair : FairZ (cost w) ℓ (fun x => (F).guide.q x - (F).guide.q ℓ) :=
  ⟨h.fee_ok, (h.q_swirl hl).hol.sub (.const _), fun _ hx =>
   ((h.q_swirl hl).moves hx).price.mono ((neg_nonpos.mpr h.fee_ok).trans h.nonneg)⟩

omit hl in
lemma data_fair (x : Launch K) :
    FairZ (cost w) x (fun x => data B g c (crop B gloss x)) :=
  ⟨h.fee_ok, h.cropped x, fun _ _ =>
    (h.data_price (crop_room ..).wide).mono (neg_nonpos.mpr h.fee_ok)⟩

omit hl in
lemma j_fair (x : Launch K) : FairZ (cost w) x (F).guide.j := by
  refine .pi' fun i => ?_
  fin_cases i
  · exact FairZ.one.mono h.fee_ok
  · change FairZ _ _ (fun y => (data B g c (crop B gloss y)).2.1 / B.s)
    refine ⟨h.fee_ok, holDiv (h.cropped x).snd.fst _, fun y _ => ?_⟩
    zprice [h.data_price (crop_room B y).wide, h.cost, h.base.trans h.cost_ge]
  · exact FairZ.zero.mono h.fee_ok

lemma fair :
    FairZ (cost w) ℓ ((F).guide.probe ((F).guide.q ℓ)) :=
  (h.q_fair hl).pair ((h.data_fair ℓ).fst.pair (h.j_fair ℓ))

omit hl in
lemma tile_fair (x : Launch K) :
    FairZ (cost w) x (fun y => B.tile y - B.tile x) := by
  refine ⟨h.fee_ok, (holDiv (Hol.id.apply 1) _).sub (.const _), fun y hy => ?_⟩
  change Price _ (y 1 / B.s - x 1 / B.s)
  rw [← sub_div]
  change Price _ ((y - x) 1 / B.s)
  zprice [show High _ (y - x) from hy, h.cost, h.base.trans h.cost_ge, h.fee_ok]

omit hl in
lemma base_fair (x : Launch K) : FairZ (cost w) x (fun y => y 0 - x 0) :=
  ⟨h.fee_ok, (Hol.id.apply 0).sub (.const _), fun y hy =>
    ((show High _ (y - x) from hy).price.apply 0).mono
      ((neg_nonpos.mpr h.fee_ok).trans h.fee_ok)⟩

omit hl in
lemma d_tile (x v : Launch K) : difZ (F).fringe.tile x v = v 1 / B.s :=
  ((Tip.id x v).tile B).val

omit hl in
lemma d_base (x v : Launch K) : difZ (F).fringe.base x v = v 0 :=
  ((Tip.id x v).atIdx 0).val

omit hl in
lemma fringe_ready (x : Launch K) :
    (F).fringe.Ready (cost w) (F).guide x := by
  have a := (h.data_fair x).snd
  refine ⟨(h.tile_fair x).pair ((h.base_fair x).pair
    (a.fst.pair (a.snd.pair (FairZ.zero.mono h.fee_ok)))),
    fun y _ => ?_, dotProduct_zero _, ?_⟩
  · change ![1, (F).fringe.tilt y / B.s, 0] = _
    ext i
    rw [Pi.add_apply, Pi.smul_apply, grad3, grad3, h.d_tile, h.d_base]
    fin_cases i <;> simp [div_eq_mul_inv]
  · rw [h.d_tile]
    exact zero_div _

end Gate

/-! ## Seed normalization

For ordinary control we will work via the round ray model.
We normalize the initial data and check its approximations,
including the data for first variations. The fixed-angular
approximation (not corotating) will suffice.
-/

open AxK Ext.Round Geod.Round

lemma sp_dot (u v : K4) : ksp u ⬝ᵥ ksp v = u ⬝ᵥ v - u 0 * v 0 := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact (Fin.sum_univ_succ (fun i => u i * v i)).symm

lemma dir_sp (x : K4) : sdir x = ksp (dr x) := by
  exact ext3 rfl rfl rfl

namespace Dime.Paid
variable {X : Type} [Pouch X] {x : X} {b : Board} {i : Grade} {f g : X → K4}

@[dime_rule] lemma sp (h : Paid b x f i) : Paid b x (fun y => ksp (f y)) (i + 1) := by
  refine (Cost.pi (b.pos i).le ?_).mono ?_
  · exact fun a => (h.apply a.succ).cost
  rw [b.add, b.one]
  karith [b.pos i]

@[dime_rule diff] lemma spDiff (h : Paid b x (fun y => f y - g y) i) :
    Paid b x (fun y => ksp (f y) - ksp (g y)) (i + 1) := h.sp
end Dime.Paid

lemma turn_eq (θ) (x : KV 3) :
    turn θ x = ![K.cos θ * x 0 - K.sin θ * x 1, K.sin θ * x 0 + K.cos θ * x 1, x 2] :=
  ext3 rfl rfl rfl

lemma turn_zero (x : KV 3) : turn 0 x = x := by
  simp only [turn_eq, K.cos_zero, K.sin_zero, one_mul, zero_mul, sub_zero, zero_add]
  exact ext3 rfl rfl rfl

lemma n_zero (x : K4) : n 0 x = sdir x := by
  rw [n, neg_zero, zero_div, zero_mul, turn_zero]

lemma dn_zero (x v : K4) :
    dn 0 x v = (srad x)⁻¹ • (ksp v - (dr x ⬝ᵥ v) • sdir x) := by
  rw [dn, n_zero, neg_zero, zero_div, zero_mul, turn_zero, zero_mul, zero_smul, sub_zero]

lemma axial_eq (x : KV 3) : axial x = ![-x 1, x 0, 0] := ext3 rfl rfl rfl

/-- Even at singular angular speeds. -/
lemma front_size (s g z) : size (front s g z) ≤ 1 := by
  let w := W s g z
  let u := K.sqrt (w ⬝ᵥ w)
  change size (u⁻¹ • w) ≤ 1
  rcases (K.sqrt_nonneg (w ⬝ᵥ w)).eq_or_lt with h | h
  · rw [show u = 0 from h.symm, inv_zero, zero_smul, Cart.size_zero]
    exact zero_le_one
  change 0 < u at h
  rw [Cart.size_smul, abs_inv, abs_of_pos h, inv_mul_le_iff₀ h, mul_one]
  refine size_pi_le h.le fun i => ?_
  rw [Cart.size_k]
  apply le_of_sq_le_sq _ h.le
  have e : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sq_abs, sq, show u ^ 2 = w ⬝ᵥ w from K.sq_sqrt e]
  exact Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)

lemma sqrt27 : K.sqrt 27 = 3 * rt :=
  K.sqrt_eq (mul_nonneg (by norm_num) rt_pos.le) (by rw [mul_pow, rt_sq]; norm_num)

lemma r27 : K.sqrt 27 ∈ Icc 5 5.3 :=
  ⟨by karith [sqrt27, rt_bounds.1], by karith [sqrt27, rt_bounds.2]⟩

lemma r27_cost : |K.sqrt 27| ≤ 6 ∧ 5 ≤ K.sqrt 27 :=
  ⟨by rw [abs_of_nonneg (K.sqrt_nonneg _)]; exact r27.2.trans (by norm_num), r27.1⟩

lemma rescale_twice (x : Phase K) {a : K} (h : a ≠ 0) :
    rescale a (rescale a⁻¹ x) = x :=
  Prod.ext rfl (smul_inv_smul₀ h _)

lemma rescale_vel (a : K) (g : Background K) (z : Phase K) :
    vel g (rescale a z) = a • vel g z := by
  simp only [vel, rescale, Matrix.mulVec_smul, smul_neg]

attribute [dime_expand] Round.T

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K)

/-- Pace; can be negative on the southern cap with
its reversed orientation. Converts an actual affine duration to
one for the seed with normalized pace. -/
@[dime_expand] def lam := T (bolt B gloss g c l)
def seed := rescale (lam B g c l)⁻¹ (port B g c l)

@[dime_expand] def lam₀ := sign B / rt
@[dime_expand] def front₀ := sign B • ksp (A₀ B gloss l)
@[dime_expand] def sine := impact B l / secant B gloss l

lemma lam₀_model : T (bolt₀ B l) = lam₀ B := by
  rw [lam₀, bolt₀, T, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, A_time, E_time, smul_zero,
    add_zero, sqrt27, smul_eq_mul, mul_div_mul_left _ _ (by norm_num : (3 : K) ≠ 0)]

lemma lam₀_abs : |lam₀ B| ∈ Icc 0.56 0.59 := by
  rw [lam₀, abs_div, sign_abs, abs_of_pos rt_pos]
  rw [mem_Icc, le_div_iff₀ rt_pos, div_le_iff₀ rt_pos]
  exact ⟨by karith [rt_bounds.2], by karith [rt_bounds.1]⟩

lemma lam₀_inv : (lam₀ B)⁻¹ = sign B * rt := by
  have h : sign B ≠ 0 := abs_ne_zero.mp ((sign_abs B).trans_ne one_ne_zero)
  rw [lam₀, inv_div, div_eq_iff h, mul_right_comm, ← sq, sign_sq, one_mul]

lemma front₀_unit : front₀ B l ⬝ᵥ front₀ B l = 1 := by
  rw [front₀, smul_dotProduct, dotProduct_smul, sp_dot, A_unit, A_time, mul_zero, sub_zero,
    smul_smul, ← sq, sign_sq, one_smul]

lemma front₀_model :
    (3 : K)⁻¹ • ksp ((lam₀ B)⁻¹ • bolt₀ B l) = front₀ B l := by
  have e : ksp (E₀ B) = 0 := by
    rw [E_dt, ksp_smul, show ksp dt = 0 from ext3 rfl rfl rfl, smul_zero]
  rw [bolt₀, lam₀_inv, ksp_smul, ksp_add, ksp_smul, ksp_smul, e, smul_zero, zero_add,
    smul_smul (sign B * rt), mul_assoc, ← sq, rt_sq, smul_smul, mul_comm (sign B),
    ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul, front₀]

lemma axial_D : axial (ksp (D₀ B gloss l)) = (-sine B l) • front₀ B l := by
  simp only [D₀, A₀, front₀, seat_eq, sine, axial_eq, J, smul_smul]
  apply ext3
  all_goals simp [ksp]
  · ring
  · rw [mul_assoc, ← mul_assoc (sign B), ← sq, sign_sq, one_mul]

lemma pitch₀ :
    -(axial (ksp (D₀ B gloss l)) ⬝ᵥ front₀ B l) = sine B l := by
  rw [axial_D, smul_dotProduct, front₀_unit, smul_eq_mul, mul_one, neg_neg]

lemma radial_bolt : D₀ B gloss l ⬝ᵥ bolt B gloss g c l = tD B gloss g c l := by
  rw [bolt_frame]
  simp only [dotProduct_add, dotProduct_smul, DA, DH, D_unit, smul_eq_mul]
  rw [dotProduct_comm, E_dot, D_time]
  simp

end

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma lam_err : Cost l (fun x => lam B g c x - lam₀ B) (f.C ^ 1400 * B.s) := by
  unfold lam
  refine Cost.model (fun x => T (bolt₀ B x)) ?_ (lam₀_model B)
  pay h [h.launch hl, rt_cost, r27_cost]

lemma lam_abs : |lam B g c l| ∈ Icc 0.55 0.6 := by
  have e : abs (|lam B g c l| - |lam₀ B|) ≤ 0.01 :=
    (abs_abs_sub_abs_le_abs_sub ..).trans (by pay h [h.lam_err hl])
  exact ⟨by karith [(lam₀_abs B).1, (abs_le.mp e).1], by karith [(lam₀_abs B).2, (abs_le.mp e).2]⟩

lemma lam_ne : lam B g c l ≠ 0 :=
  abs_pos.mp ((by norm_num : (0 : K) < 0.55).trans_le (h.lam_abs hl).1)

lemma scale : rescale (lam B g c l) (seed B g c l) = port B g c l :=
  rescale_twice _ (h.lam_ne hl)

lemma pace : Round.pace g (seed B g c l) = 1 := by
  rw [Round.pace, seed, rescale_vel, h.port_vel hl, T, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  exact inv_mul_cancel₀ (h.lam_ne hl)

lemma null : energy g (seed B g c l) = 0 := by
  simp only [energy, seed, rescale_vel, h.port_vel hl]
  simp only [rescale, port, smul_dotProduct, dotProduct_smul, h.momentum_null hl, smul_zero,
    zero_div]

lemma seed_dr : dr (seed B g c l).1 = D₀ B gloss l := start_dr _ _ (h.radius_pos hl)

lemma seed_dir : sdir (seed B g c l).1 = ksp (D₀ B gloss l) := by rw [dir_sp, h.seed_dr hl]

lemma seed_rad : srad (seed B g c l).1 = B.r (l 1) := start_radius _ _ (h.radius_pos hl).le

lemma seed_R : R B.s (seed B g c l).1 = B.R (l 1) := by
  rw [R, h.seed_rad hl, Bay.r, add_sub_cancel_left, mul_div_cancel_left₀ _ h.s.ne']

lemma seed_vel : vel g (seed B g c l) = (lam B g c l)⁻¹ • bolt B gloss g c l := by
  rw [seed, rescale_vel, h.port_vel hl]

lemma seed_radial :
    dr (seed B g c l).1 ⬝ᵥ vel g (seed B g c l) = (lam B g c l)⁻¹ * tD B gloss g c l := by
  rw [h.seed_dr hl, h.seed_vel hl, dotProduct_smul, radial_bolt, smul_eq_mul]

lemma v_cost : Cost l (fun x => Round.V B.s g (seed B g c x)) B.s := by
  refine Cost.as_germ (fun x => ((lam B g c x)⁻¹ * tD B gloss g c x) / B.s) ?_ ?_
  · pay h [h.launch hl, h.lam_err hl, (h.lam_abs hl).1, rt_cost]
  filter_upwards [hl.germ] with x hx
  rw [Round.V, h.seed_radial hx]

-- The `Seed` input uses corotating pitch even though we
-- use fixed-direction pitch for the output estimates.
-- For the former we only need a bound, using small axial field;
-- for the latter we calculate the launch model carefully.

lemma seed_run : Seed B.s g (seed B g c l) := by
  refine ⟨h.pace hl, h.null hl, ?_, ?_, ?_, Or.inr ((by norm_num : (0.1 : K) ≤ 2).trans
    (h.vertical hl))⟩
  · rw [h.seed_R hl]
    pay h [hl.coords]
  · pay h [h.v_cost hl]
  · have turn_axial (θ x) : axial (turn θ x) = turn θ (axial x) := by
      rw [turn_eq, turn_eq, axial_eq, axial_eq]
      simp
      constructor <;> ring
    rw [Round.pitch, n, turn_axial, h.seed_dir hl, axial_D, turn_eq]
    set θ := -B.s / 3 * T (seed B g c l).1
    pay h [h.launch hl, front_size B.s g (seed B g c l), K.abs_cos_le_one θ, K.abs_sin_le_one θ]

lemma w_err :
    Cost l (fun x => W 0 g (seed B g c x) - front₀ B x) (f.C ^ 2000 * B.s) := by
  refine Cost.model (fun x => (3 : K)⁻¹ • (ksp ((lam₀ B)⁻¹ • bolt₀ B x)
    - (0 : K) • ksp (D₀ B gloss x))) ?_ (fun x => by rw [zero_smul, sub_zero, front₀_model])
  refine Cost.as_germ (fun x => (B.r (x 1))⁻¹ •
    (ksp ((lam B g c x)⁻¹ • bolt B gloss g c x) -
      ((lam B g c x)⁻¹ * tD B gloss g c x) • ksp (D₀ B gloss x)) -
    (3 : K)⁻¹ • (ksp ((lam₀ B)⁻¹ • bolt₀ B x) -
      (0 : K) • ksp (D₀ B gloss x))) ?_ ?_
  · pay h [h.launch hl, h.lam_err hl, (h.lam_abs hl).1, (lam₀_abs B).1, rt_cost]
  filter_upwards [hl.germ] with x hx
  rw [W, dn_zero, h.seed_rad hx, h.seed_radial hx, h.seed_dir hx, h.seed_vel hx]

lemma speed_cost :
    Cost l (fun x => W 0 g (seed B g c x) ⬝ᵥ W 0 g (seed B g c x) - 1)
      (f.C ^ 2200 * B.s) := by
  refine Cost.model (fun x => front₀ B x ⬝ᵥ front₀ B x) ?_ (front₀_unit B)
  pay h [h.w_err hl, h.axes hl]

lemma speed_lo : 0.9 ≤ W 0 g (seed B g c l) ⬝ᵥ W 0 g (seed B g c l) :=
  margin (y := 1) (by pay h [h.speed_cost hl]) (by norm_num)

lemma front_err : Cost l (fun x => front 0 g (seed B g c x) - front₀ B x) (f.C ^ 2500 * B.s) := by
  refine Cost.model (fun x => (K.sqrt 1)⁻¹ • front₀ B x) ?_
    (fun x => by rw [K.sqrt_one, inv_one, one_smul])
  simp only [front]
  pay h [h.axes hl, h.w_err hl, h.speed_cost hl, h.speed_lo hl]

lemma pitch_err :
    Cost l (fun x => Round.pitch 0 g (seed B g c x) - sine B x) (f.C ^ 2700 * B.s) := by
  refine Cost.as_germ (fun x =>
    -((-sine B x) • front₀ B x ⬝ᵥ front 0 g (seed B g c x)) -
    -((-sine B x) • front₀ B x ⬝ᵥ front₀ B x)) ?_ ?_
  · pay h [h.front_err hl, h.axes hl]
  filter_upwards [hl.germ] with x hx
  rw [← axial_D, pitch₀, Round.pitch, n_zero, h.seed_dir hx]

lemma seed_offset :
    Cost l (fun x => seed B g c x - (l 0 • E₀ B, 0)) (f.C ^ 500) := by
  change Cost l (fun x => (B.start gloss x - l 0 • E₀ B, (lam B g c x)⁻¹ • momentum B g c x - 0)) _
  pay h [h.base_offset hl, h.launch hl, h.lam_err hl, (h.lam_abs hl).1, rt_cost]

lemma seed_hol : HolAt (seed B g c) l := (h.seed_offset hl).unoffset.1

lemma seed_frame : Round.Frame B.s g (seed B g c l) := by
  simpa only [sail_zero] using
    (h.service.read (h.seed_run hl) (t := 0) (by norm_num)).frame

end Gate

/-! ### Regularity tools -/

attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart

lemma radial_dr (z v : V4 K) : radial z v = dr z ⬝ᵥ v := by
  rw [dot4, radial, dr, radius_eq]
  change (_ + _ + _) / _ =
    0 * _ + ((gloss.radius z)⁻¹ * z 1) * _ + ((gloss.radius z)⁻¹ * z 2) * _ +
      ((gloss.radius z)⁻¹ * z 3) * _
  ring

section
variable {X : Type} [Pouch X] {x v : X} {a : X → K4} {da : K4}

lemma tip_R (h : Tip x v a da) (p : 0 < srad (a x)) (s) :
    Tip x v (fun x => R s (a x)) ((dr (a x) ⬝ᵥ da) / s) := by
  unfold R
  simp_rw [radius_eq] at p ⊢
  rw [← radial_dr]
  exact ((h.radius p).subConst _).divConst _

lemma hol_T (h : HolAt a x) : HolAt (fun x => T (a x)) x :=
  ((Tip.ofHol (h.apply 0) 0).divConst _).hol

lemma hol_R (h : HolAt a x) (p : 0 < srad (a x)) (s) : HolAt (fun x => R s (a x)) x :=
  (tip_R (Tip.ofHol h 0) p s).hol

lemma hol_dot {n} {a b : X → Fin n → K} (h : HolAt a x) (k : HolAt b x) :
    HolAt (fun x => a x ⬝ᵥ b x) x := h.bilinear k (dotProductBilin K K)

lemma hol_sp (h : HolAt a x) : HolAt (fun x => ksp (a x)) x :=
  holAt_pi_iff.mpr fun i => h.apply i.succ

lemma hol_dir (h : HolAt a x) (p : 0 < srad (a x)) : HolAt (fun x => sdir (a x)) x :=
  (((hol_rad p).comp h).inv p.ne').smul (hol_sp h)

lemma hol_dr (h : HolAt a x) (p : 0 < srad (a x)) : HolAt (fun x => dr (a x)) x := by
  have d := hol_dir h p
  refine holAt_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact .const 0
  · exact d.apply 0
  · exact d.apply 1
  · exact d.apply 2

lemma hol_axial {a : X → KV 3} (h : HolAt a x) : HolAt (fun x => axial (a x)) x := by
  refine holAt_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (h.apply 1).neg
  · exact h.apply 0
  · exact .const 0

lemma dif_zero_of_constant {Y : Type} [Pouch Y] {f : X → Y} {k : Y}
    (e : ∀ᶠ y in nhdsZ x, f y = k) : difZ f x v = 0 :=
  ((Tip.const k).congr (g := f) (e.mono fun _ t => t.symm)).val

end

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma seed_rad_pos : 0 < srad (seed B g c l).1 := by
  rw [h.seed_rad hl]
  exact h.radius_pos hl

lemma hol_front : HolAt (front 0 g) (seed B g c l) := by
  have p := h.seed_rad_pos hl
  have v := (h.seed_frame hl).hol.1
  have a : HolAt (W 0 g) (seed B g c l) := by
    unfold W
    simp only [dn_zero]
    exact (((hol_rad p).comp HolAt.id.fst).inv p.ne').smul
      ((hol_sp v).sub ((hol_dot (hol_dr HolAt.id.fst p) v).smul (hol_dir HolAt.id.fst p)))
  have e := lt_of_lt_of_le (by norm_num : (0 : K) < 0.9) (h.speed_lo hl)
  exact (((Tip.ofHol (hol_dot a a) 0).sqrt e).hol.inv (K.sqrt_pos.mpr e).ne').smul a

lemma hol_pitch : HolAt (Round.pitch 0 g) (seed B g c l) := by
  unfold Round.pitch
  simp only [n_zero]
  exact (hol_dot (hol_axial (hol_dir HolAt.id.fst (h.seed_rad_pos hl))) (h.hol_front hl)).neg

lemma rad_cost :
    Cost l (fun x => R B.s (seed B g c x).1) (f.C ^ 10) := by
  refine Cost.as_germ (fun x => B.R (x 1)) ?_ ?_
  · pay h [hl.coords]
  filter_upwards [hl.germ] with x hx
  rw [h.seed_R hx]

lemma varies {v : Launch K} (hv : size v ≤ 1) :
    Varies B.s g (seed B g c l) (difZ (seed B g c) l v) (f.C ^ 500) := by
  have hz := h.seed_hol hl
  have q := h.seed_frame hl
  have pace_h : HolAt (Round.pace g) (seed B g c l) := hol_T q.hol.1
  have energy_h : HolAt (energy g) (seed B g c l) :=
    ((Tip.ofHol (hol_dot HolAt.id.snd q.hol.1) 0).divConst _).hol
  constructor
  · rw [← pace_h.difZ_comp hz]
    exact dif_zero_of_constant (hl.germ.mono fun _ hx => h.pace hx)
  · rw [← energy_h.difZ_comp hz]
    exact dif_zero_of_constant (hl.germ.mono fun _ hx => h.null hx)
  · rw [← (tip_R (Tip.ofHol hz v).fst (h.seed_rad_pos hl) B.s).val]
    pay h [(h.rad_cost hl).dif v hv]
  · rw [← q.hol.2.1.difZ_comp hz]
    pay h [(h.v_cost hl).dif v hv]

end Gate

/-! ## Short round times: readiness -/

/-- Time passes in normalized units in the model. -/
def Short (t : K) : Prop := |t| ≤ 0.00001

lemma via {t u : K} : u ∈ uIcc 0 t ↔ ∃ v ∈ Icc 0 1, t * v = u := by
  rw [← segment_eq_uIcc, segment_eq_image]
  simp only [mul_zero, smul_eq_mul, zero_add, mem_image]
  simp only [mul_comm _ t]

namespace Short
variable {t u : K}

lemma zero : Short 0 := by unfold Short; norm_num
lemma bound (h : Short t) : |t| ≤ 4 := h.trans (by norm_num)
lemma mul (h : Short t) (k : u ∈ Icc 0 1) : Short (t * u) := by
  rw [Short, abs_mul, abs_of_nonneg k.1]
  exact (mul_le_of_le_one_right (abs_nonneg t) k.2).trans h

lemma via_time (h : Short t) (k : u ∈ uIcc 0 t) : Short u :=
  let ⟨_, a, e⟩ := via.mp k
  e ▸ h.mul a

end Short

structure SmallSpace (x : V4 K) : Prop where
  x₁ : |x 1| ≤ 4
  x₂ : |x 2| ≤ 4
  x₃ : |x 3| ≤ 4

lemma smallSpace {x : V4 K} (h : gloss.radius x ≤ 4) :
    SmallSpace x := by
  have d := pow_le_pow_left₀ (Bay.radius_nn x) h 2
  rw [Bay.radius_sq] at d
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    karith [d, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

lemma band_disc {x y : K4} (h : |srad x - 3| ≤ 0.001) (k : High 0 (y - x)) :
    y ∈ band := by
  change |srad y - 3| ≤ 0.01
  rw [radius_eq] at h ⊢
  have range : 1 ≤ gloss.radius x ∧ gloss.radius x ≤ 4 :=
    ⟨by karith [(abs_le.mp h).1], by karith [(abs_le.mp h).2]⟩
  have m := smallSpace range.2
  have p : Price 0 (x 1) ∧ Price 0 (x 2) ∧ Price 0 (x 3) := by
    zprice +sign [m.x₁, m.x₂, m.x₃]
  have s := Swirl.id 0 x
  have a : Held (around 0 x) 0 (fun x => x) :=
    ⟨s.atIdx _, (s.atIdx 1).quiet le_rfl p.1,
      (s.atIdx 2).quiet le_rfl p.2.1, (s.atIdx 3).quiet le_rfl p.2.2⟩
  have e : High 0 (gloss.radius y - gloss.radius x) := (a.radius range.1).moves k
  exact (abs_sub_le _ (gloss.radius x) _).trans (by karith [faint e, h])

/-- A safety packet in momentum scale ≤1 can be used here in
unit scales, as long as time fits the budget. Since our flights
are short and the scale exceeds a half, no change to the budget
is needed. -/
lemma unit_safe {g : Background K} {z : Phase K} {s a : K} {u : ℝ}
    (p : Safe u (Round.scale a) g z s) (ha : |a| ≤ 1) (hs : |s| ≤ 1) :
    Safe u unit g z s := by
  have pays : unit.Pays u := by
    constructor
    all_goals simp only [unit]; zprice [p.nonneg]
  obtain ⟨b, r, L, t, pf, low⟩ := p.tank
  refine ⟨p.nonneg, pays, p.reach, ⟨b, r, L, ?_, pf, low⟩, p.hol⟩
  refine { t with pos_p := one_pos, time := ?_, momentum := ?_, bounds := ?_ }
  · simp only [Scale.time, unit, div_one, one_mul]
    exact hs.trans t.one_le
  · exact fun h => (t.momentum h).trans
      (mul_le_mul_of_nonneg_left ha (zero_le_one.trans t.one_le))
  · intro _ _ h k
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := t.bounds h k
    exact ⟨a₁, a₂, a₃, a₄, a₅⟩

section
variable (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K) (t : K)

/-- Actual affine time corresponding to normalized time `t`. -/
@[dime_expand] def scaled := t / lam B g c l

def flown := sail g (seed B g c l) t

end

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl
variable {t : K} (ht : Short t)
include ht

lemma reading : Reading f.U f.m B.s f.E g (seed B g c l) t :=
  h.service.read (h.seed_run hl) ht.bound

lemma end_frame : Round.Frame B.s g (flown B g c l t) := (h.reading hl ht).frame

variable [IntegrationTheory]

lemma travel : size ((flown B g c l t).1 - B.start gloss l) ≤ 0.001 := by
  have flow := (h.service.fuel (h.seed_run hl) ht.bound).1.unitReach.flow
  have e := congrArg Prod.fst (flow.sub (a := 0) (b := t) .rfl)
  rw [Prod.fst_sub, sail_zero, fst_integralZ] at e
  change (flown B g c l t).1 - B.start gloss l = _ at e
  rw [e]
  apply le_trans (size_integralZ_le (c := 10) ?_ ?_)
  · rw [boxZ_mass_k, sub_zero]
    unfold Short at ht
    karith [ht]
  · rw [boxZ_set_k]
    exact flow.lifts_rhs.fst
  · rw [boxZ_set_k]
    exact fun u k => (h.end_frame hl (ht.via_time k)).bounds.2

lemma end_north : 1 ≤ B.orient (flown B g c l t).1 3 := by
  refine margin ?_ (show 1 ≤ B.orient (B.start gloss l) 3 - 0.001 by karith [h.north hl])
  have k : |(flown B g c l t).1 3 - B.start gloss l 3| ≤ 0.001 := by
    rw [← Pi.sub_apply, ← Cart.size_k]
    exact (size_apply_le ..).trans (h.travel hl ht)
  unfold Bay.orient
  split
  · change |-_ - -_| ≤ _
    rw [neg_sub_neg, abs_sub_comm]
    exact k
  exact k

lemma polar_run : polarRun g (seed B g c l) t := by
  intro u k
  refine le_trans (by norm_num) ((h.end_north hl (ht.via_time k)).trans ?_)
  unfold Bay.orient
  split
  · exact neg_le_abs _
  exact le_abs_self _

lemma fuel : Fuel g (seed B g c l) t f.U 1e-5 :=
  (h.service.fuel (h.seed_run hl) ht.bound).2 (h.polar_run hl ht)

lemma scaled_bound : |scaled B g c l t| ≤ 1 := by
  rw [scaled, abs_div, div_le_iff₀ (abs_pos.mpr (h.lam_ne hl))]
  unfold Short at ht
  karith [(h.lam_abs hl).1, ht]

lemma flown_scale :
    sail g (port B g c l) (scaled B g c l t) = rescale (lam B g c l) (flown B g c l t) := by
  rw [← h.scale hl]
  exact (h.fuel hl ht).scale _ (h.lam_ne hl)

end Gate

variable [IntegrationTheory] [Geod.Theory]

section
variable {h : ℝ} {w : Scale} {d : Guide K} {a : Coord K} (r : d.Ready h w a)
include r

lemma hol_ride : HolAt d.ride a := by
  have k := r.ride_fair.holAt.fst.add (.const (d.Z a, 0))
  simpa only [Guide.report, sub_add_cancel] using k

lemma heading_eq : d.heading a = vel d.g (d.ride a) :=
  ((Tip.ofHol (hol_ride r) (0, 1)).set r.ride_time).fst.val

end

lemma scaled_mul (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K) (t v : K) :
    scaled B g c l (t * v) = scaled B g c l t * v := by
  unfold scaled; ring

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Cleared l)
include h hl
variable {t : K} (ht : Short t)
include ht

local notation "F" => fan B g c
local notation "ℓ" => B.label l
local notation "a" => (ℓ, scaled B g c l t)

lemma ride_scaled : (F).guide.ride a = rescale (lam B g c l) (flown B g c l t) := by
  rw [h.ride hl, h.flown_scale hl.wide ht]

lemma end_position : (F).guide.Z a = (flown B g c l t).1 := by
  rw [Guide.Z, h.ride_scaled hl ht]; rfl

lemma safe (u : ℝ) (hu : 0 ≤ u)
    (k : ∀ v ∈ Icc (0 : K) 1, Hol g (disc u ((F).guide.Z (ℓ, scaled B g c l t * v)))) :
    Safe u unit g ((F).guide.start ℓ ((F).guide.j ℓ)) (scaled B g c l t) := by
  obtain ⟨lo, hi⟩ := h.lam_abs hl.wide
  apply unit_safe («a» := lam B g c l) _ (hi.trans (by norm_num)) (h.scaled_bound hl.wide ht)
  rw [h.start hl, ← h.scale hl.wide]
  refine (h.fuel hl.wide ht).paid _ _ (h.lam_ne hl.wide) ?_ hu ?_ ?_
  · constructor
    all_goals simp only [Round.scale]; zprice +sign [hu, lo, hi]
  · zprice [hu]
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := via.mp hy
    specialize k v hv
    rw [← scaled_mul, h.end_position hl (ht.mul hv)] at k
    exact k

lemma ready : (F).guide.Ready (cost w) unit a := by
  refine ⟨h.fair hl, ?_, h.safe hl ht _ h.fee_ok ?_, ?_⟩
  · dsimp only; rw [h.target hl]; exact h.socket_margin hl.wide
  · intro v _
    exact (h.metric.hol _).mono fun _ hy => High.mono hy h.cost_ge
  · intro v hv x hx
    dsimp only at hx
    rw [← scaled_mul, h.end_position hl (ht.mul hv)] at hx
    exact h.profile.symm _ (band_disc (h.end_frame hl.wide (ht.mul hv)).band
      (High.mono hx h.fee_ok))

lemma heading :
    (F).guide.heading a = lam B g c l • vel g (flown B g c l t) := by
  rw [heading_eq (h.ready hl ht), h.ride_scaled hl ht, rescale_vel]
  rfl

lemma time : (F).guide.heading a 0 * sign B ∈ Icc 2 4 := by
  have m : |(lam B g c l * sign B * K.sqrt 27) - 3| ≤ 0.1 := by
    refine abs_model (lam₀ B * sign B * K.sqrt 27) ?_ ?_
    · pay h [h.lam_err hl.wide, rt_cost, r27_cost]
    rw [sqrt27, lam₀, div_mul_eq_mul_div, ← sq, sign_sq]
    field_simp [rt_pos.ne']
  obtain ⟨lo, hi⟩ := abs_le.mp m
  obtain ⟨p, q⟩ := (h.end_frame hl.wide ht).pace
  have k :
      (F).guide.heading a 0 * sign B =
      (lam B g c l * sign B * K.sqrt 27) * Round.pace g (flown B g c l t) := by
    rw [h.heading hl ht, Pi.smul_apply, smul_eq_mul, Round.pace, T, mul_assoc _ (K.sqrt 27),
      mul_div_cancel₀ _ (K.sqrt_pos.mpr (by norm_num)).ne']
    ring
  rw [k]
  have r : 0 ≤ Round.pace g (flown B g c l t) := by karith [p]
  exact ⟨by karith [mul_le_mul_of_nonneg_right lo r, p],
    by karith [mul_le_mul_of_nonneg_right hi r, q]⟩

omit ht in
lemma ready_zero : (F).guide.Ready (cost w) unit (ℓ, 0) := by
  simpa only [scaled, zero_div] using h.ready hl Short.zero

omit ht in
lemma heading_zero : (F).guide.heading (ℓ, 0) = bolt B gloss g c l := by
  rw [heading_eq (h.ready_zero hl), h.ride_zero hl]
  exact h.port_vel hl.wide

end Gate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
