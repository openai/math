module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode.Currency

/-!
# Tying the launch vectors and choosing the null velocity

At a launch from a tie zone the ray must be exactly tangent
to a wall contour. We impose this by restricting the search for
a null vector to the kernel of a linear form (softly gated elsewhere).
On the tie zone this constraint solves for radial velocity in terms
of the other three; we turn these coefficients off smoothly, returning
to zero radial velocity.

There are crossed scales here. In particular two of these coefficients
will have very strong smallness, using the time and yaw bounds in the
wall contract. We carry the estimates through one derivative in
**launch** labels.
We then solve the null and normal constraints in this harness,
with the estimates we will need for understanding pitch,
variation frames, and secular drift.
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
set_option linter.unusedSectionVars false -- uniform contract hypotheses internally

section
variable {T : Type} [Field T] (B : Bay T) (o : Tools T)
  (c : Conduit T)

/-- Smooth payment gate. Active only in the due zone, equal to 1
in the tie zone. -/
def mask (m : Bool) (l : Launch T) : T :=
  o.rise (100 * (-0.23 - bitSign m * l 1)) *
  o.rise (10000 * (l 2 ^ 2 - 0.05)) *
  o.rise (10000 * (0.08 - l 2 ^ 2))

@[dime_expand] def normal (m : Bool) (l : Launch T) :=
  c.F m (foot o l)

@[dime_expand] def slot (m : Bool) (l : Launch T) :=
  mask o m l / normal o c m l 1

/-- Softly normalized wall conormal, contribution from one wall. -/
@[dime_expand] def notch (m : Bool) (l : Launch T) :=
  slot o c m l • normal o c m l

@[dime_expand] def pin (l : Launch T) :=
  notch o c false l + notch o c true l

variable (l : Launch T)

@[dime_expand] def aim := put 0 0 (omega o (l 1))
@[dime_expand] def across := put 0 0 (J (omega o (l 1)))

@[dime_expand] def gain :=
  -(B.s * B.h) * (secant B o l / B.r (l 1) / B.p)

/-- Required radial velocities on E, A and H. -/
@[dime_expand] def cE := -(B.s * B.h) * pin o c l 0
@[dime_expand] def cA := gain B o l * (pin o c l ⬝ᵥ aim o l)
@[dime_expand] def cH := (gain B o l * secant B o l) * (pin o c l ⬝ᵥ across o l)

end

variable [Zoom]

/-! ## Buffer zones -/

lemma faint {x : K} (h : High 0 x) : |x| ≤ 0.0001 := by
  exact ((h.abs_lt (show Low 0 (0.0001 : K) by zprice [])).le).trans (by norm_num)

section
variable {m : Bool} {l x : Launch K}

lemma mask_tie (h : l ∈ tie m) : mask gloss m l = 1 := by
  have sq : (l 2) ^ 2 ∈ Icc (0.225 ^ 2) (0.275 ^ 2) := by
    rw [← sq_abs (l 2)]
    exact ⟨pow_le_pow_left₀ (by norm_num) h.2.1 _, pow_le_pow_left₀ (abs_nonneg _) h.2.2 _⟩
  simp only [mask, gloss]
  rw [K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le,
    K.smoothTransition.one_of_one_le, one_mul, one_mul]
  · karith [sq.2]
  · karith [sq.1]
  · karith [h.1]

lemma bit_faint {z : K} (h : High 0 z) : |bitSign m * z| ≤ 0.0001 := by
  unfold bitSign
  split <;> simpa using faint h

lemma signed_diff (a : High 0 (x - l)) :
    |bitSign m * x 1 - bitSign m * l 1| ≤ 0.0001 := by
  rw [← mul_sub]
  exact bit_faint (a.apply 1)

lemma abs_diff (a : High 0 (x - l)) (i : Fin 3) :
    |x i| - |l i| ∈ Icc (-(0.0001 : K)) 0.0001 :=
  abs_le.mp ((abs_abs_sub_abs_le_abs_sub ..).trans (faint (a.apply i)))

lemma buffered (h : l ∉ due m) (a : High 0 (x - l)) :
    100 * (-0.23 - bitSign m * x 1) < 0 ∨
    10000 * (x 2 ^ 2 - 0.05) < 0 ∨ 10000 * (0.08 - x 2 ^ 2) < 0 := by
  simp only [due, mem_ofPred, mem_Icc, not_and_or, not_le] at h
  rcases h with h | h | h
  · left
    karith [h, (abs_le.mp (signed_diff (m := m) a)).1]
  · right; left
    have i : |x 2| ≤ 0.222 := by karith [h, (abs_diff a 2).2]
    have t := pow_le_pow_left₀ (abs_nonneg _) i 2
    rw [sq_abs] at t
    karith [t]
  · right; right
    have i : 0.289 ≤ |x 2| := by karith [h, (abs_diff a 2).1]
    have t := pow_le_pow_left₀ (by norm_num) i 2
    rw [sq_abs] at t
    karith [t]

lemma mask_zero (h : l ∉ due m) (a : High 0 (x - l)) : mask gloss m x = 0 := by
  simp only [mask, gloss]
  rcases buffered h a with h' | h' | h' <;> rw [K.smoothTransition.zero_of_nonpos h'.le] <;> simp

lemma notch_zero (c : Conduit K) (h : l ∉ due m) (a : High 0 (x - l)) :
    notch gloss c m x = 0 := by simp [notch, slot, mask_zero h a]

structure Consult (m : Bool) (x : Launch K) : Prop where
  trench_ok : foot gloss x ∈ trench
  own : owns m (foot gloss x)
  impact : 0.2 ≤ |x 2|

lemma consult_near (hx : Wide x) (d : l ∈ due m) (a : High 0 (x - l)) :
    Consult m x := by
  have lo : 0.2 ≤ |x 2| := by karith [d.2.1, (abs_diff a 2).1]
  refine ⟨⟨hx.slab.le, ?_⟩, ?_, lo⟩
  · rw [a_foot]
    exact ⟨by karith [lo], by karith [d.2.2, (abs_diff a 2).2]⟩
  · change bitSign m * x 1 ≤ -0.2
    karith [d.1, (abs_le.mp (signed_diff (m := m) a)).2]

lemma self_near : High 0 (l - l) := by rw [sub_self]; exact .zero

lemma consult (hl : Wide l) (d : l ∈ due m) : Consult m l := consult_near hl d self_near

lemma due_tie (t : l ∈ tie m) : l ∈ due m :=
  ⟨t.1.trans (by norm_num), (show (0.221 : K) ≤ 0.225 by norm_num).trans t.2.1,
    t.2.2.trans (by norm_num)⟩

lemma not_due (d : l ∈ due m) : l ∉ due (!m) := by
  intro q
  have e : (bitSign (!m) : K) = -bitSign m := by cases m <;> simp [bitSign]
  have i := q.1
  rw [e, neg_mul] at i
  karith [d.1, i]

end

/-- A buffered launch region; moving within width zero
(i.e. the standard arc disc) stays in `Wide`. -/
structure Room (l : Launch K) : Prop where
  slab : |l 1| ≤ 0.99
  transverse : |l 2| ≤ 2.99

namespace Room
variable {x l : Launch K}

lemma of_field (h : l ∈ field) : Room l :=
  ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩

lemma near (h : Room l) (a : High 0 (x - l)) : Wide x :=
  ⟨by karith [h.slab, (abs_diff a 1).2], by karith [h.transverse, (abs_diff a 2).2]⟩

lemma wide (h : Room l) : Wide l := h.near self_near

end Room

variable [GenericTheory] [ArcTheory] [ElemTheory]

lemma Fee.cost_rise (f : Fee) (x : K) : Cost x K.smoothTransition (f.C * 10) := by
  have hol : HolAt K.smoothTransition x := ⟨_, hol_smoothTransition _⟩
  refine .make hol ?_ (fun v hv => ?_)
  · rw [Cart.size_k, abs_of_nonneg (K.smoothTransition.nonneg _)]
    exact (K.smoothTransition.le_one _).trans (by karith [f.ten])
  rw [Cart.size_k] at hv ⊢
  obtain ⟨t, ht, pt⟩ :=
    (eventually_ne_puncturedZ.and ((hol.hasDifZ v).limZ 1)).exists
  have err := faint (pt.high zero_lt_one)
  beta_reduce at err
  generalize hq : t⁻¹ • (_ : K) = q at err
  have bd : |q| ≤ f.C := by
    rw [← hq, smul_eq_mul, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht)]
    refine (f.lip ..).trans ?_
    rw [add_sub_cancel_left, smul_eq_mul, abs_mul]
    rw [mul_comm _ f.C]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hv) f.pos.le
  rw [abs_sub_comm] at err
  rw [← sub_add_cancel (difZ ..) q]
  exact (abs_add_le ..).trans ((add_le_add err bd).trans (by karith [f.ten]))

lemma Purse.cost_mask {f : Fee} {B : Bay K} {l : Launch K} (h : Purse f B)
    (hl : Wide l) (m : Bool) : Cost l (mask gloss m) (f.C ^ 60) := by
  let a (x : Launch K) := 100 * (-0.23 - bitSign m * x 1)
  let b (x : Launch K) := 10000 * (x 2 ^ 2 - 0.05)
  let c (x : Launch K) := 10000 * (0.08 - x 2 ^ 2)
  obtain ⟨qa, qb, qc⟩ :
      Cost l a (f.C ^ 10) ∧ Cost l b (f.C ^ 10) ∧ Cost l c (f.C ^ 10) := by
    unfold a b c
    pay h [hl.coords]
  change Cost l (fun x => K.smoothTransition (a x) * K.smoothTransition (b x) *
    K.smoothTransition (c x)) _
  pay h [(f.cost_rise _).comp qa, (f.cost_rise _).comp qb, (f.cost_rise _).comp qc]

/-! ## Through the wall normal -/

attribute [local instance low] Pouch.group Pouch.moduleK Pouch.price Pouch.arc Pouch.cart

section
variable {Y : Type} [Pouch Y] {f f₀ : V4 K → Y} {b : V4 K} {e : K}

lemma Cost.of_error (h : Error f f₀ b e) (hf : HolAt f b) (hf₀ : HolAt f₀ b) :
    Cost b (fun x => f x - f₀ x) (2 * e) := by
  refine ⟨hf.sub hf₀, fun v hv => ?_⟩
  rw [hf.difZ_sub hf₀, two_mul]
  exact add_le_add h.val (h.dif v hv)

lemma Cost.of_small (h : Error f (fun _ => 0) b e) (hf : HolAt f b) : Cost b f (2 * e) := by
  simpa only [sub_zero] using Cost.of_error h hf (.const _)

lemma Cost.of_near_zero {X : Type} [Pouch X] {x : X} {p : K} {g : X → Y}
    (hp : 0 < p) (h : ∀ y, High 0 (y - x) → g y = 0) : Cost x g p :=
  as_germ (fun _ => 0) (const (by rw [Cart.size_zero]; exact hp.le))
    (by filter_upwards [disc_mem_nhdsZ 0] with y hy; exact (h y hy).symm)

end

structure Toll (f : Fee) (B : Bay K) (c : Conduit K) (m : Bool) (l : Launch K) : Prop where
  total : Cost l (normal gloss c m) (f.C ^ 200)
  lo : B.p ^ 2 ≤ |normal gloss c m l 1|
  time : Cost l (fun x => normal gloss c m x 0) (f.C ^ 200 * B.s ^ 10)
  compass : Cost l (fun x => normal gloss c m x ⬝ᵥ aim gloss x) (f.C ^ 200 * B.s ^ 10)

lemma pay_yaw (c : Conduit K) (m : Bool) (x : Launch K) (hj : x 2 ≠ 0) :
    -(c.yaw m (foot gloss x) / x 2) = normal gloss c m x ⬝ᵥ aim gloss x := by
  have e : put 0 0 (J (y (foot gloss x))) = -x 2 • aim gloss x := by
    rw [foot, y_put, J_smul, J_J, aim, put_smul, mul_zero, smul_neg, neg_smul]
  rw [Conduit.yaw, e, dotProduct_smul, smul_eq_mul, neg_mul, neg_div, neg_neg,
    mul_div_cancel_left₀ _ hj]; rfl

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

omit hl in
lemma rate_card (m : Bool) {b} (hb : b ∈ trench) :
    Cost b (c.F m) (f.C ^ 20) ∧
    Cost b (fun v => c.F m v 0) (2 * B.s ^ 10) ∧
    Cost b (c.yaw m) (2 * B.s ^ 10) := by
  have t := h.wall.point m b hb
  have two : |b 2| ≤ 0.72 := (norm_coord (y b) 0).trans hb.2.2
  have three : |b 3| ≤ 0.72 := (norm_coord (y b) 1).trans hb.2.2
  have tail : Cost b y (f.C ^ 5) := by pay h [Cost.coord two, Cost.coord three]
  have model : Cost b (fun v => put 0 0 (y v)) (f.C ^ 15) := by pay h [tail]
  have total : Cost b (c.F m) (f.C ^ 20) := by
    pay h [model, Cost.of_error t.field t.hol_F model.hol]
  have yaw : Cost b (c.yaw m) (f.C ^ 60) := by
    unfold Conduit.yaw; pay h [total, tail]
  exact ⟨total, Cost.of_small t.time (t.hol_F.apply _), Cost.of_small t.compass yaw.hol⟩

lemma toll {m} (a : Consult m l) : Toll f B c m l := by
  obtain ⟨n, t, y⟩ := h.rate_card m a.trench_ok
  obtain ⟨hol, d⟩ := (h.foot_offset hl).unoffset
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold normal; pay h [n.comp' hol d]
  · refine ((h.wall.point _ _ a.trench_ok).slope a.own).trans ?_
    unfold bitSign
    split
    · rw [neg_one_mul]; exact neg_le_abs _
    · rw [one_mul]; exact le_abs_self _
  · unfold normal; pay h [t.comp' hol d]
  · refine Cost.as_germ (fun x => -(c.yaw m (foot gloss x) / x 2)) ?_ ?_
    · pay h [y.comp' hol d, hl.coords, a.impact]
    · filter_upwards [disc_mem_nhdsZ 0] with x hx
      exact pay_yaw c m x (abs_pos.mp (by karith [(abs_diff hx 2).1, a.impact]))

lemma normal_price {m} (a : Consult m l) : ExactPrice 0 (normal gloss c m l 1) := by
  have t := h.toll hl a
  zprice +sign [(t.total.apply 1).abs, t.lo, h.grain, f.coin]

lemma notch_cost (m : Bool) :
    Cost l (notch gloss c m) (f.C ^ 500 / B.p ^ 4) ∧
    Cost l (fun x => notch gloss c m x 0) (B.s ^ 9) ∧
    Cost l (fun x => notch gloss c m x ⬝ᵥ aim gloss x) (B.s ^ 9) := by
  by_cases d : l ∈ due m
  · simp only [notch, Pi.smul_apply, smul_dotProduct]
    pay h [h.toll hl (consult hl d), h.cost_mask hl m]
  · refine ⟨?_, ?_, ?_⟩ <;> apply Cost.of_near_zero (by pay h) <;>
      intro x hx <;> simp [notch_zero c d hx]

lemma pin_cost :
    Cost l (pin gloss c) (f.C ^ 510 / B.p ^ 4) ∧
    Cost l (fun x => pin gloss c x 0) (10 * B.s ^ 9) ∧
    Cost l (fun x => pin gloss c x ⬝ᵥ aim gloss x) (10 * B.s ^ 9) := by
  simp only [pin, Pi.add_apply, add_dotProduct]
  pay h [h.notch_cost hl false, h.notch_cost hl true]

lemma pin_tie {m} (t : l ∈ tie m) :
    pin gloss c l 1 = 1 ∧
    normal gloss c m l = normal gloss c m l 1 • pin gloss c l := by
  have d := due_tie t
  have z := notch_zero c (not_due d) self_near
  have i : pin gloss c l = notch gloss c m l := by
    unfold pin
    cases m
    · exact (congrArg (_ + ·) z).trans (add_zero _)
    · exact (congrArg (· + _) z).trans (zero_add _)
  rw [i, notch, slot, mask_tie t, one_div]
  have nz := (h.normal_price hl (consult hl d)).low.ne_zero
  exact ⟨inv_mul_cancel₀ nz, (smul_inv_smul₀ nz _).symm⟩

end Gate

section
variable {T : Type} [Field T] (B : Bay T) (o : Tools T) (c : Conduit T) (l : Launch T)

/-- Harnessed vectors. -/
@[dime_expand] def E₁ := E₀ B + cE B o c l • D₀ B o l
@[dime_expand] def A₁ := A₀ B o l + cA B o c l • D₀ B o l
@[dime_expand] def H₁ := H₀ B o l + cH B o c l • D₀ B o l

end

structure Harness (B : Bay K) (c : Conduit K) (l : Launch K) : Prop where
  cE : Cost l (cE B gloss c) (B.s ^ 9)
  cA : Cost l (cA B gloss c) (B.s ^ 9)
  cH : Cost l (cH B gloss c) (B.s / B.p ^ 5)
  E_err : Cost l (fun x => E₁ B gloss c x - E₀ B) (B.s ^ 8)
  A_err : Cost l (fun x => A₁ B gloss c x - A₀ B gloss x) (B.s ^ 8)
  H_err : Cost l (fun x => H₁ B gloss c x - H₀ B gloss x) (B.s / B.p ^ 6)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma harness : Harness B c l := by
  constructor
  all_goals
    try simp only [E₁, A₁, H₁, add_sub_cancel_left]
    pay h [h.axes hl, h.pin_cost hl]

lemma north_pos : 0 < B.orient (B.start gloss l) 3 :=
  lt_of_lt_of_le (by norm_num) (h.north hl)

/-- The form is normalized so radial motion pairs to -1 on a tie. -/
def strap : V4 K →ₗ[K] K where
  toFun v :=
    -(B.s * B.h) * (pin gloss c l ⬝ᵥ difZ (B.cap gloss) (B.start gloss l) v)
  map_add' x y := by
    rw [(B.cap_hol _ (h.north_pos hl)).difZ_dir_add, dotProduct_add, mul_add]
  map_smul' a x := by
    rw [(B.cap_hol _ (h.north_pos hl)).difZ_dir_smul, dotProduct_smul,
      RingHom.id_apply, smul_eq_mul, mul_left_comm]; rfl

lemma strap_pull (v : V4 K) :
    h.strap hl (B.velocity gloss (foot gloss l) v) =
    -(B.s * B.h) * (pin gloss c l ⬝ᵥ B.scale v) := by
  change _ * (_ ⬝ᵥ difZ (B.cap gloss) _ _) = _
  rw [B.dif_cap _ _ (h.north_pos hl), Bay.start,
    h.pull_velocity (foot gloss l) _ (h.radius_pos hl)]

lemma strap_ang {w : V4 K} {r : K} (hr : r ≠ 0) {z : V2 K}
    (e : B.velocity gloss (foot gloss l) (put 0 0 z) = r • w) :
    h.strap hl w =
    (-(B.s * B.h) * B.p⁻¹ / r) * (pin gloss c l ⬝ᵥ put 0 0 z) := by
  have k : B.scale (put 0 0 z) = B.p⁻¹ • put 0 0 z := by simp [Bay.scale, put_smul]
  rw [div_mul_eq_mul_div, eq_div_iff hr, mul_comm, ← smul_eq_mul, ← map_smul,
    ← e, strap_pull, k, dotProduct_smul, smul_eq_mul, ← mul_assoc]

lemma strap_E : h.strap hl (E₀ B) = cE B gloss c l := by
  rw [← velocity_E B l, strap_pull, dot4]
  simp [Bay.scale, put, y, cE]

lemma strap_D : h.strap hl (D₀ B gloss l) = -pin gloss c l 1 := by
  rw [← velocity_D, strap_pull, dot4]
  simp [Bay.scale, put, y]
  have := h.s
  have := h.h_pos
  field_simp

lemma strap_A : h.strap hl (A₀ B gloss l) = cA B gloss c l := by
  rw [h.strap_ang hl (div_pos (h.radius_pos hl) (sec_pos ..)).ne' (velocity_A B l),
    cA, gain, aim, div_div_eq_mul_div]
  ring

lemma strap_H : h.strap hl (H₀ B gloss l) = cH B gloss c l := by
  have pos : 0 < span B gloss l := div_pos (h.radius_pos hl) (pow_pos (sec_pos ..) _)
  rw [h.strap_ang hl pos.ne' (velocity_H B l), span, cH, gain, across, div_div_eq_mul_div]
  ring

lemma strap_harness {m} (t : l ∈ tie m) :
    h.strap hl (E₁ B gloss c l) = 0 ∧
    h.strap hl (A₁ B gloss c l) = 0 ∧
    h.strap hl (H₁ B gloss c l) = 0 := by
  simp [E₁, A₁, H₁, strap_E, strap_D, strap_A, strap_H, (h.pin_tie hl t).1]

lemma strap_zero {v} {m} (t : l ∈ tie m) (q : h.strap hl v = 0) :
    c.F m (foot gloss l) ⬝ᵥ difZ (B.cap gloss) (B.start gloss l) v = 0 := by
  change normal gloss c m l ⬝ᵥ _ = 0
  rw [(h.pin_tie hl t).2, smul_dotProduct]
  have i := (mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr h.sh_pos.ne')
  rw [i, smul_zero]

end Gate

/-! ## Solving for the null velocity

Inside the harness, first project off the meridian by one scalar
pivot, then take the forward quadratic root and normalize.
-/
section
variable {T : Type} [Field T] (B : Bay T) (o : Tools T)
  (g : Background T) (c : Conduit T) (l : Launch T)

@[dime_expand] def form (x y : V4 T) := bil (g (B.start o l)) x y
@[dime_expand] def pivot := form B o g l (H₁ B o c l) (H₀ B o l)
@[dime_expand] def bendE := -form B o g l (E₁ B o c l) (H₀ B o l) / pivot B o g c l
@[dime_expand] def bendA := -form B o g l (A₁ B o c l) (H₀ B o l) / pivot B o g c l

@[dime_expand] def E₂ := E₁ B o c l + bendE B o g c l • H₁ B o c l
@[dime_expand] def A₂ := A₁ B o c l + bendA B o g c l • H₁ B o c l

@[dime_expand] def ee := form B o g l (E₂ B o g c l) (E₂ B o g c l)
@[dime_expand] def ea := form B o g l (E₂ B o g c l) (A₂ B o g c l)
@[dime_expand] def aa := form B o g l (A₂ B o g c l) (A₂ B o g c l)

@[dime_expand] def discQ := ea B o g c l ^ 2 - ee B o g c l * aa B o g c l
def rootDisc := o.rt (discQ B o g c l)
@[dime_expand] def ratio := (rootDisc B o g c l - ea B o g c l) / aa B o g c l

@[dime_expand] def plank := E₂ B o g c l + ratio B o g c l • A₂ B o g c l
@[dime_expand] def baseQ := -form B o g l (plank B o g c l) (E₀ B)

/-- Time and aim components of bolt. -/
@[dime_expand] def tE := (baseQ B o g c l)⁻¹
@[dime_expand] def tA := tE B o g c l * ratio B o g c l

/-- The launch null velocity. -/
@[dime_expand] def bolt := tE B o g c l • plank B o g c l

@[dime_expand] def tH :=
  tE B o g c l * bendE B o g c l + tA B o g c l * bendA B o g c l

@[dime_expand] def tD :=
  tE B o g c l * cE B o c l + tA B o g c l * cA B o c l +
    tH B o g c l * cH B o c l

/-- The pitch in the launch covector. -/
@[dime_expand] def tilt := -B.s * form B o g l (bolt B o g c l) (row B o l)
end

/-- Positive square root of three. -/
def rt : K := K.sqrt 3
lemma rt_sq : rt ^ 2 = 3 := K.sq_sqrt (by norm_num)
lemma rt_bounds : rt ∈ Icc 1.73 1.74 :=
  ⟨le_of_sq_le_sq (by rw [rt_sq]; norm_num) (K.sqrt_nonneg _),
    le_of_sq_le_sq (by rw [rt_sq]; norm_num) (by norm_num)⟩
lemma rt_pos : 0 < rt := lt_of_lt_of_le (by norm_num) rt_bounds.1

lemma rt_cost : |rt| ≤ 2 ∧ 1 ≤ rt :=
  ⟨by rw [abs_of_pos rt_pos]; karith [rt_bounds.2], by karith [rt_bounds.1]⟩

section
variable (B : Bay K) (l : Launch K)

/-- Velocity models. -/
@[dime_expand] def plank₀ := E₀ B + (rt / 3) • A₀ B gloss l
@[dime_expand] def bolt₀ := (3 : K) • E₀ B + rt • A₀ B gloss l

lemma plank_bolt : (3 : K) • plank₀ B l = bolt₀ B l := by
  rw [plank₀, smul_add, smul_smul, mul_div_cancel₀ _ (by norm_num)]
  rfl
end

variable [KerrK.Theory]

/-- The sharp estimate on `bend` (meridian correction) uses the mixed
orthogonality of E and A to H plus the sharp harness estimate on E
and A. Since the D-component of H₁ is itself of order spin (with
grain costs), the D-component of the meridian correction will thus
be cubic. -/
structure Projection (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K)
    (l : Launch K) : Prop extends MetricCosts f B g l, Harness B c l where
  pivot_err : Cost l (fun x => pivot B gloss g c x - 1) (B.s / B.p ^ 7)
  pivot_lo : 0.5 ≤ pivot B gloss g c l
  bend_e : Cost l (bendE B gloss g c) (f.C ^ 500 * B.s ^ 2)
  bend_a : Cost l (bendA B gloss g c) (f.C ^ 500 * B.s ^ 2)
  err_E : Cost l (fun x => E₂ B gloss g c x - E₀ B) (f.C ^ 700 * B.s ^ 2)
  err_A : Cost l (fun x => A₂ B gloss g c x - A₀ B gloss x) (f.C ^ 700 * B.s ^ 2)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma projection : Projection f B g c l := by
  have a := h.costs hl
  have b := h.harness hl
  have d : Cost l (fun x => pivot B gloss g c x - 1) (B.s / B.p ^ 7) := by
    refine Cost.model (fun x => bil (refForm B x) (H₀ B gloss x) (H₀ B gloss x)) ?_
      (fun x => by rw [ref_H, H_unit])
    unfold pivot form
    pay h [a, b]
  have lo : 0.5 ≤ pivot B gloss g c l := by
    have t : |pivot B gloss g c l - 1| ≤ 0.1 := by pay h [d]
    karith [(abs_le.mp t).1]
  obtain ⟨u, v⟩ :
      Cost l (bendE B gloss g c) (f.C ^ 500 * B.s ^ 2) ∧
      Cost l (bendA B gloss g c) (f.C ^ 500 * B.s ^ 2) := by
    constructor
    · unfold bendE
      simp only [form, E₁, bil_add_left, bil_smul_left]
      pay h [a, b, d, lo]
    · unfold bendA
      simp only [form, A₁, bil_add_left, bil_smul_left]
      pay h [a, b, d, lo]
  refine ⟨a, b, d, lo, u, v, ?_, ?_⟩
  · simp only [E₂, add_sub_right_comm (E₁ B gloss c _)]
    pay h [a, b, u]
  · simp only [A₂, add_sub_right_comm (A₁ B gloss c _)]
    pay h [a, b, v]

end Gate

structure RootCosts (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K)
    (l : Launch K) : Prop extends Projection f B g c l where
  ee_err : Cost l (fun x => ee B gloss g c x - (-1 / 3)) (f.C ^ 550 * B.s)
  ea_val : Cost l (ea B gloss g c) (f.C ^ 550 * B.s)
  aa_err : Cost l (fun x => aa B gloss g c x - 1) (f.C ^ 550 * B.s)
  aa_lo : 0.5 ≤ aa B gloss g c l
  disc_err : Cost l (fun x => discQ B gloss g c x - 1 / 3) (f.C ^ 560 * B.s)
  disc_lo : 0.3 ≤ discQ B gloss g c l
  root_err : Cost l (fun x => rootDisc B gloss g c x - rt / 3) (f.C ^ 600 * B.s)
  ratio_err : Cost l (fun x => ratio B gloss g c x - rt / 3) (f.C ^ 620 * B.s)

lemma margin {x y z : K} (h : |x - y| ≤ 0.001) (k : z ≤ y - 0.001) : z ≤ x := by
  karith [(abs_le.mp h).1, k]

lemma root_model : K.sqrt (1 / 3) = rt / 3 := by
  apply le_antisymm <;> apply le_of_sq_le_sq
  all_goals try rw [K.sq_sqrt (by norm_num), div_pow, rt_sq]; norm_num
  · exact div_nonneg rt_pos.le (by norm_num)
  · exact K.sqrt_nonneg _

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma root_costs : RootCosts f B g c l := by
  have a := h.projection hl
  have e : Cost l (fun x => ee B gloss g c x - (-1 / 3)) (f.C ^ 550 * B.s) := by
    unfold ee form
    refine Cost.model (fun x => bil (refForm B x) (E₀ B) (E₀ B)) ?_
      (fun x => by rw [ref_E, E_unit])
    pay h [a]
  have w₀ : Cost l (fun x => ea B gloss g c x - 0) (f.C ^ 550 * B.s) := by
    unfold ea form
    refine Cost.model (fun x => bil (refForm B x) (E₀ B) (A₀ B gloss x)) ?_
      (fun x => by rw [ref_E, E_dot, A_time]; ring)
    pay h [a]
  have q : Cost l (fun x => aa B gloss g c x - 1) (f.C ^ 550 * B.s) := by
    unfold aa form
    refine Cost.model (fun x => bil (refForm B x) (A₀ B gloss x) (A₀ B gloss x)) ?_
      (fun x => by rw [ref_A, A_unit])
    pay h [a]
  have qlo : 0.5 ≤ aa B gloss g c l := margin (y := 1) (by pay h [q]) (by norm_num)
  have d : Cost l (fun x => discQ B gloss g c x - 1 / 3) (f.C ^ 560 * B.s) := by
    unfold discQ
    refine Cost.model (fun _ => 0 ^ 2 - (-1 / 3) * 1) ?_ (by intro; norm_num)
    pay h [e, w₀, q]
  have dlo : 0.3 ≤ discQ B gloss g c l := margin (y := 1 / 3) (by pay h [d]) (by norm_num)
  have r : Cost l (fun x => rootDisc B gloss g c x - rt / 3) (f.C ^ 600 * B.s) := by
    refine Cost.model (fun _ => K.sqrt (1 / 3)) ?_ (fun _ => root_model)
    change Cost l (fun x => K.sqrt (discQ B gloss g c x) - _) _
    pay h [d, dlo]
  refine ⟨a, e, by simpa using w₀, q, qlo, d, dlo, r, ?_⟩
  unfold ratio
  refine Cost.model (fun _ => (rt / 3 - 0) / 1) ?_ (by simp)
  pay h [w₀, q, qlo, r, rt_cost]

end Gate

structure BoltCosts (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K)
    (l : Launch K) : Prop extends RootCosts f B g c l where
  plank_err : Cost l (fun x => plank B gloss g c x - plank₀ B x) (f.C ^ 740 * B.s)
  base_err : Cost l (fun x => baseQ B gloss g c x - 1 / 3) (f.C ^ 1100 * B.s)
  base_lo : 0.3 ≤ baseQ B gloss g c l
  time_err : Cost l (fun x => tE B gloss g c x - 3) (f.C ^ 1120 * B.s)
  bolt_err : Cost l (fun x => bolt B gloss g c x - bolt₀ B x) (f.C ^ 1300 * B.s)
  cost : Cost l (bolt B gloss g c) (f.C ^ 130)
  aim_err : Cost l (fun x => tA B gloss g c x - rt) (f.C ^ 1130 * B.s)
  aim_lo : 1 ≤ tA B gloss g c l
  meridian : Cost l (tH B gloss g c) (f.C ^ 520 * B.s ^ 2)
  radial : Cost l (tD B gloss g c) (B.s ^ 3 / B.p ^ 6)

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma bolt_costs : BoltCosts f B g c l := by
  have a := h.root_costs hl
  have p : Cost l (fun x => plank B gloss g c x - plank₀ B x) (f.C ^ 740 * B.s) := by
    unfold plank plank₀
    pay h [a, rt_cost]
  have b : Cost l (fun x => baseQ B gloss g c x - 1 / 3) (f.C ^ 1100 * B.s) := by
    unfold baseQ form
    refine Cost.model (fun x => -bil (refForm B x) (plank₀ B x) (E₀ B)) ?_ ?_
    · pay h [a, p, rt_cost]
    intro x
    rw [plank₀, bil_add_left, bil_smul_left, ref_E, E_unit, ref_A, dotProduct_comm, E_dot, A_time]
    ring
  have lo : 0.3 ≤ baseQ B gloss g c l := margin (y := 1 / 3) (by pay h [b]) (by norm_num)
  have t : Cost l (fun x => tE B gloss g c x - 3) (f.C ^ 1120 * B.s) := by
    unfold tE
    refine Cost.model (fun _ => (1 / 3)⁻¹) ?_ (by intro; norm_num)
    pay h [b, lo]
  have k : Cost l (fun x => bolt B gloss g c x - bolt₀ B x) (f.C ^ 1300 * B.s) := by
    unfold bolt
    refine Cost.model (fun x => (3 : K) • plank₀ B x) ?_ (plank_bolt B)
    pay h [p, t, a, rt_cost]
  have j : Cost l (fun x => tA B gloss g c x - rt) (f.C ^ 1130 * B.s) := by
    unfold tA
    refine Cost.model (fun _ => 3 * (rt / 3)) ?_ (by intro; ring)
    pay h [t, a, rt_cost]
  refine ⟨a, p, b, lo, t, k, ?_, j, margin (y := rt) (by pay h [j])
    (by karith [rt_bounds.1]), ?_, ?_⟩
  · pay h [a, k, rt_cost]
  · pay h [a, j, t, rt_cost]
  · pay h [a, j, t, rt_cost]

lemma pivot_pos : 0 < pivot B gloss g c l :=
  lt_of_lt_of_le (by norm_num) (h.projection hl).pivot_lo
lemma aa_pos : 0 < aa B gloss g c l :=
  lt_of_lt_of_le (by norm_num) (h.root_costs hl).aa_lo
lemma disc_pos : 0 < discQ B gloss g c l :=
  lt_of_lt_of_le (by norm_num) (h.root_costs hl).disc_lo
lemma base_pos : 0 < baseQ B gloss g c l :=
  lt_of_lt_of_le (by norm_num) (h.bolt_costs hl).base_lo
lemma aim_pos : 0 < tA B gloss g c l := one_pos.trans_le (h.bolt_costs hl).aim_lo

structure Clear (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K) : Prop where
  pivot : ExactPrice 0 (pivot B gloss g c l)
  aa : ExactPrice 0 (aa B gloss g c l)
  disc : ExactPrice 0 (discQ B gloss g c l)
  base : ExactPrice 0 (baseQ B gloss g c l)

omit h hl in
lemma bright {x : K} (a : 0.3 ≤ x) (b : x ≤ 3) : ExactPrice 0 x := by
  zprice +sign [a, b]

lemma clear : Clear B g c l := by
  have z := h.bolt_costs hl
  have k (y : K) {x : K} (a : |x - y| ≤ 0.001) (b : 0.31 ≤ y ∧ y ≤ 2) : ExactPrice 0 x :=
    bright (margin a (by karith [b.1])) (by karith [(abs_le.mp a).2, b.2])
  refine ⟨k 1 ?_ (by norm_num), k 1 ?_ (by norm_num),
    k (1 / 3) ?_ (by norm_num), k (1 / 3) ?_ (by norm_num)⟩
  all_goals pay h [z]

lemma bolt_time : bil (g (B.start gloss l)) (bolt B gloss g c l) (E₀ B) = -1 := by
  rw [bolt, bil_smul_left, tE, ← neg_neg (bil ..)]
  exact (mul_neg ..).trans (congrArg Neg.neg (inv_mul_cancel₀ (h.base_pos hl).ne'))

lemma bolt_H : bil (g (B.start gloss l)) (bolt B gloss g c l) (H₀ B gloss l) = 0 := by
  have t : pivot B gloss g c l ≠ 0 := (h.pivot_pos hl).ne'
  rw [bolt, bil_smul_left, plank, bil_add_left, bil_smul_left, E₂, A₂, bendE, bendA]
  unfold pivot form at *
  simp only [bil_add_left, bil_smul_left, div_mul_cancel₀ _ t, add_neg_cancel, mul_zero, add_zero]

lemma bolt_null : bil (g (B.start gloss l)) (bolt B gloss g c l) (bolt B gloss g c l) = 0 := by
  rw [bolt, bil_smul_left, bil_smul_right]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  rw [plank, bil_add_left, bil_smul_left, bil_add_right, bil_add_right,
    bil_smul_right, bil_smul_right, bil_symm _ (A₂ B gloss g c l) (E₂ B gloss g c l) (h.symm hl)]
  change ee B gloss g c l + ratio B gloss g c l * ea B gloss g c l +
    _ * (ea B gloss g c l + _ * aa B gloss g c l) = 0
  have d : rootDisc B gloss g c l ^ 2 = discQ B gloss g c l := K.sq_sqrt (h.disc_pos hl).le
  unfold discQ at d
  unfold ratio
  rw [div_mul_cancel₀ _ (h.aa_pos hl).ne']
  have := h.aa_pos hl
  field_simp
  karith [d]

lemma bolt_tangent {m} (t : l ∈ tie m) :
    c.F m (foot gloss l) ⬝ᵥ difZ (B.cap gloss) (B.start gloss l) (bolt B gloss g c l) = 0 := by
  apply h.strap_zero hl t
  obtain ⟨u, v, w⟩ := h.strap_harness hl t
  simp [bolt, plank, E₂, A₂, u, v, w]

end Gate

lemma bolt_frame (B : Bay K) (g : Background K) (c : Conduit K) (l : Launch K) :
    bolt B gloss g c l = tE B gloss g c l • E₀ B +
      tA B gloss g c l • A₀ B gloss l +
      tH B gloss g c l • H₀ B gloss l +
      tD B gloss g c l • D₀ B gloss l := by
  rw [bolt, plank, smul_add, smul_smul, ← tA]
  simp only [E₂, A₂, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← tH]
  simp only [E₁, A₁, H₁, smul_add, smul_smul, tD, add_smul]
  abel

/-! ## Pitch, and axes adapted to the launch covector

We need a vector `needle`, the variation in the radial direction
with adjusted time so it lies in the kernel. It's large;
sliding it by a multiple of the null vector, we get
`counter` which is very close to radial.

We estimate the pitch (tilt) to leading order here including
its derivative. In particular that derivative in impact is
strict; this will give the needed twist separation.
-/

section
variable {T : Type} [Field T] (B : Bay T) (o : Tools T)
  (g : Background T) (c : Conduit T) (l : Launch T)

@[dime_expand] def needle := row B o l - (tilt B o g c l / B.s) • E₀ B
@[dime_expand] def slip := curl B o l / tA B o g c l
def counter := needle B o g c l + slip B o g c l • bolt B o g c l

/-- The actual label variation giving needle. -/
@[dime_expand] def vane : Launch T := ![-(tilt B o g c l / B.s), 1, 0]

end

@[dime_expand] def tilt₀ (B : Bay K) (l : Launch K) :=
  wind / B.e * l 2 * (3 * rt)

/-- Impact axis. -/
@[dime_expand] def spur : Launch K := ![0, 0, 1]

attribute [dime_expand] Bay.dnorm

lemma spur_norm (B : Bay K) : B.dnorm spur = ![0, 0, 1 / B.p] := by simp [spur, Bay.dnorm]

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma needle_kernel : bil (g (B.start gloss l)) (bolt B gloss g c l) (needle B gloss g c l) = 0 := by
  rw [needle, bil_sub_right, bil_smul_right, h.bolt_time hl, tilt, form,
    neg_mul, neg_div, mul_div_cancel_left₀ _ h.s.ne']; ring

lemma counter_kernel : bil (g (B.start gloss l)) (bolt B gloss g c l) (counter B gloss g c l) = 0 := by
  rw [counter, bil_add_right, bil_smul_right, h.bolt_null hl,
    h.needle_kernel hl, mul_zero, add_zero]

lemma aim_pair :
    Cost l (fun x => form B gloss g x (bolt B gloss g c x) (A₀ B gloss x) - rt) (f.C ^ 1700 * B.s) := by
  unfold form
  refine Cost.model (fun x => bil (refForm B x) (bolt₀ B x) (A₀ B gloss x)) ?_ ?_
  · pay h [h.bolt_costs hl, rt_cost]
  intro x
  rw [bolt₀, bil_add_left, bil_smul_left, bil_smul_left, ref_E, ref_A, E_dot, A_time, A_unit]
  ring

lemma radial_pair :
    Cost l (fun x => form B gloss g x (bolt B gloss g c x) (D₀ B gloss x)) (f.C ^ 1700 * B.s) := by
  unfold form
  refine Cost.as_eq (fun x => bil (g (B.start gloss x)) (bolt B gloss g c x) (D₀ B gloss x) -
    bil (refForm B x) (bolt₀ B x) (D₀ B gloss x)) ?_ ?_
  · pay h [h.bolt_costs hl, rt_cost]
  intro x
  rw [bolt₀, bil_add_left, bil_smul_left, bil_smul_left, ref_E, ref_A, E_dot, D_time,
    dotProduct_comm, DA]
  ring

lemma tilt_expand :
    tilt B gloss g c l =
      wind / B.e * l 2 *
        (B.r (l 1) / secant B gloss l * form B gloss g l (bolt B gloss g c l) (A₀ B gloss l)) -
      B.s * form B gloss g l (bolt B gloss g c l) (D₀ B gloss l) := by
  have e : B.s * curl B gloss l =
      wind / B.e * l 2 * (B.r (l 1) / secant B gloss l) := by
    rw [curl, impact, Bay.h]
    refine Eq.trans ?_ (one_mul _)
    rw [← mul_inv_cancel₀ (mul_ne_zero h.s.ne' h.p.ne')]
    ring
  rw [tilt, row]
  unfold form
  rw [bil_sub_right, bil_smul_right, neg_mul, mul_sub, neg_sub, ← mul_assoc, e, mul_assoc]

lemma tilt_err : Cost l (fun x => tilt B gloss g c x - tilt₀ B x) (f.C ^ 100 * B.e ^ 3) := by
  refine Cost.as_germ (fun x =>
    (wind / B.e * x 2 *
      (B.r (x 1) / secant B gloss x * form B gloss g x (bolt B gloss g c x) (A₀ B gloss x)) -
      B.s * form B gloss g x (bolt B gloss g c x) (D₀ B gloss x)) -
    (wind / B.e * x 2 * (3 / 1 * rt) - 0)) ?_ ?_
  · pay h [h.axes hl, h.aim_pair hl, h.radial_pair hl, rt_cost]
  filter_upwards [hl.germ] with x hx
  rw [h.tilt_expand hx, tilt₀, div_one, sub_zero]

lemma tilt_cost : Cost l (tilt B gloss g c) (f.C ^ 30 / B.e) := by
  pay h [h.tilt_err hl, hl.coords, rt_cost]

lemma counter_err : size (counter B gloss g c l - D₀ B gloss l) ≤ B.s / B.p := by
  let u := slip B gloss g c l
  let y := u • (tH B gloss g c l • H₀ B gloss l + tD B gloss g c l • D₀ B gloss l)
  let e := u * tE B gloss g c l - tilt B gloss g c l / B.s
  have eq : counter B gloss g c l = D₀ B gloss l + y + e • E₀ B := by
    rw [counter, needle, row, bolt_frame]
    dsimp only [u, y, e, slip]
    rw [smul_add, smul_add, smul_add, smul_add, smul_smul, smul_smul _ (tA B gloss g c l),
      div_mul_cancel₀ _ (h.aim_pos hl).ne', sub_smul]
    abel
  have k := h.counter_kernel hl
  rw [eq, bil_add_right, bil_smul_right, bil_add_right, h.bolt_time hl,
    mul_neg_one, ← sub_eq_add_neg, sub_eq_zero] at k
  rw [eq, ← k, add_assoc, add_sub_cancel_left]
  have rad := h.radial_pair hl
  unfold form at rad
  dsimp only [y, u]
  pay h [rad, h.bolt_costs hl, rt_cost]

lemma bolt_impact : size (difZ (bolt B gloss g c) l (B.dnorm spur)) ≤ B.s / B.p ^ 2 := by
  have flat : difZ (bolt₀ B) l (B.dnorm spur) = 0 := by
    rw [← difZ_line]
    have z (t : K) : bolt₀ B (l + t • B.dnorm spur) = bolt₀ B l := by
      simp [bolt₀, A₀, spur_norm]
    simp only [z, difZ_const]
  have b := h.bolt_costs hl
  have k := b.cost.hol.sub b.bolt_err.hol
  simp only [sub_sub_cancel] at k
  rw [← sub_zero (difZ ..), ← flat, ← b.cost.hol.difZ_sub k, spur_norm]
  pay h [b]

lemma tilt_impact : ExactPrice 0 (difZ (tilt B gloss g c) l (B.dnorm spur)) := by
  have t : Tip l (B.dnorm spur) (tilt₀ B)
      (wind / B.e * (1 / B.p) * (3 * rt)) :=
    (((Tip.const (wind / B.e)).mul ((Tip.id _ _).atIdx _)).mul (.const _)).set (by
      rw [spur_norm]
      simp)
  let v := difZ (tilt B gloss g c) l (B.dnorm spur)
  have err : |v - wind / B.e * (1 / B.p) * (3 * rt)| ≤ 0.1 := by
    rw [← t.val]
    unfold v
    rw [← (h.tilt_cost hl).hol.difZ_sub t.hol, spur_norm]
    pay h [h.tilt_err hl]
  have lead : 2 ≤ wind / B.e * (1 / B.p) * (3 * rt) := by pay h [rt_cost]
  have lo : 1 ≤ v := by karith [lead, (abs_le.mp err).1]
  have hi : v ≤ 1 / B.p ^ 2 := by
    unfold v; rw [spur_norm]
    pay h [h.tilt_cost hl]
  change ExactPrice 0 v
  zprice +sign [lo, hi, h.grain]

end Gate

structure LaunchCosts (f : Fee) (B : Bay K) (g : Background K) (c : Conduit K)
    (l : Launch K) : Prop extends BoltCosts f B g c l where
  tilt : Cost l (tilt B gloss g c) (f.C ^ 30 / B.e)
  counter : size (counter B gloss g c l - D₀ B gloss l) ≤ B.s / B.p
  impact : size (difZ (bolt B gloss g c) l (B.dnorm spur)) ≤ B.s / B.p ^ 2
  root : |rt| ≤ 2 ∧ 1 ≤ rt

namespace Gate
variable {f : Fee} {B : Bay K} {g : Background K} {c : Conduit K} {w : ℝ} {l : Launch K}
  (h : Gate f B g c w) (hl : Wide l)
include h hl

lemma launch : LaunchCosts f B g c l :=
  ⟨h.bolt_costs hl, h.tilt_cost hl, h.counter_err hl, h.bolt_impact hl, rt_cost⟩

end Gate

/-! ## Secular drift at launch

We estimate differences for small changes of background and conduit.
Here we need only the change in velocity, at order zero.
We use a refinement of our currency to keep track of an arbitrarily
small parameter `d` along with all other scales.
-/

open Dime

structure Pairing (f : Fee) (B : Bay K)
    (g g' : Background K) (c c' : Conduit K) (w w' : ℝ) (d : K) : Prop where
  left : Gate f B g c w
  right : Gate f B g' c' w'
  pos : 0 < d
  change : Changed ⟨B, g, c⟩ ⟨B, g', c'⟩ d

lemma jet_mono {g g' : Background K} {d e}
    (h : Round.jetClose g g' d) (hd : d ≤ e) : Round.jetClose g g' e :=
  fun _ hx _ hj _ hv => (h _ hx _ hj _ hv).trans hd

namespace Pairing
open Purse
variable {f : Fee} {B : Bay K} {g g' : Background K} {c c' : Conduit K} {w w' : ℝ} {d : K}
  (p : Pairing f B g g' c c' w w' d)
include p

lemma metric : Round.jetClose g g' (B.s ^ 2 * d) := p.change.metric

def cash := p.left.board (B.s ^ 5 / d) ((one_le_div p.pos).mpr p.change.small)

lemma coins : Tariff p.cash f B ∧ p.cash.tick (spin.times 5 + -iw) = d := by
  have t : Tariff p.cash f B := p.left.tariff _ _
  refine ⟨t, ?_⟩
  rw [p.cash.add, p.cash.times, t.s, p.cash.neg, (tick_i p.cash).2.2.2]
  change _ * (B.s ^ 5 / d)⁻¹ = d
  rw [inv_div, mul_div_cancel₀ _ (pow_pos p.left.s _).ne']

variable {l : Launch K} (hl : Wide l)
include hl

lemma launch_metric :
    size (g (B.start gloss l) - g' (B.start gloss l)) ≤ B.s ^ 2 * d := by
  have t := p.metric _ (p.left.band hl) 0 (by decide) 0
    (by rw [Cart.size_zero]; exact zero_le_one)
  rw [iterZ_zero] at t
  exact t

lemma pin_diff :
    size (pin gloss c l - pin gloss c' l) ≤ B.s ^ 2 * d / B.p ^ 20 := by
  have q (m) :
      size (notch gloss c m l - notch gloss c' m l) ≤ B.s ^ 2 * d / B.p ^ 19 := by
    by_cases h : l ∈ due m
    · have a := consult hl h
      have err : size (normal gloss c m l - normal gloss c' m l) ≤ B.s ^ 2 * d :=
        p.change.wall m a.trench_ok
      pay p [err, p.left.cost_mask hl m, p.left.toll hl a, p.right.toll hl a]
    · rw [notch_zero c h self_near, notch_zero c' h self_near]
      pay p
  pay p [q false, q true]

lemma bolt_diff : size (bolt B gloss g c l - bolt B gloss g' c' l) ≤ B.s ^ 2 * d / B.p := by
  have a := p.left.launch hl
  have b := p.right.launch hl
  have e :
      size (E₁ B gloss c l - E₁ B gloss c' l) ≤ B.s ^ 2 * d ∧
      size (A₁ B gloss c l - A₁ B gloss c' l) ≤ B.s ^ 2 * d ∧
      size (H₁ B gloss c l - H₁ B gloss c' l) ≤ B.s ^ 2 * d := by
    pay p [p.pin_diff hl, p.right.pin_cost hl, b]
  have k := p.launch_metric hl
  have r : |rootDisc B gloss g c l - rootDisc B gloss g' c' l| ≤ f.C ^ 10000 * B.s ^ 2 * d := by
    change |K.sqrt (discQ B gloss g c l) - K.sqrt (discQ B gloss g' c' l)| ≤ _
    pay p [e, k, a, b]
  pay p [e, k, r, a, b]

end Pairing

lemma drift_all {f : Fee} {B : Bay K} {g g' : Background K} {c c' : Conduit K} {w w' : ℝ}
    (h : Gate f B g c w) (h' : Gate f B g' c' w')
    {F F' : Fan K} {b : V4 K}
    (drift : ∀ {d}, Pairing f B g g' c c' w w' d → Drift F F' b d)
    {d} (q : Changed ⟨B, g, c⟩ ⟨B, g', c'⟩ d) : Drift F F' b d := by
  have weak {x : K} (a : ∀ {e}, Drift F F' b e → x ≤ e) : x ≤ d := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    let u := min (B.s ^ 5) t
    have du : d ≤ u := le_min q.small ht.le
    have pos : 0 < u := lt_min (pow_pos h.s _) (q.nonneg.trans_lt ht)
    have e : B.s ^ 2 * d ≤ B.s ^ 2 * u := mul_le_mul_of_nonneg_left du (sq_nonneg _)
    refine (a (drift ⟨h, h', pos, ?_⟩)).trans (min_le_right ..)
    exact ⟨pos.le, min_le_left .., jet_mono q.metric e, fun i _ hb => (q.wall i hb).trans e⟩
  exact ⟨weak Drift.pos, weak Drift.vel, weak Drift.extras⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Lode
